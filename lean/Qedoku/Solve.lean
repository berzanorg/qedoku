import Qedoku.DirtyPropagate

namespace Qedoku

structure Frame where
  state : State
  remaining : UInt16
  cell : UInt8

def initFrame (frame : Frame) : Bool × Frame :=
  let nextCell := selectBranchCell frame.state
  if nextCell == 81 then
    (false, frame)
  else
    (true, { state := frame.state, remaining := cellCandidates frame.state nextCell, cell := nextCell })

def nextBranch (frame : Frame) (child : State) : Bool × Frame × State :=
  if frame.remaining == 0 then
    (false, frame, child)
  else
    let digit := ctz16 frame.remaining + 1
    let (ok, nextChild) := assignCell frame.state frame.cell digit
    (ok, { frame with remaining := frame.remaining &&& (frame.remaining - 1) }, nextChild)


def searchBranch (searchChild : State → List Grid) (state : State) (cell : UInt8) :
    List (Fin 9) → List Grid
  | [] => []
  | d :: rest =>
    let (ok, child) := assignCell state cell (UInt8.ofNat (d.val + 1))
    (if ok then searchChild child else []) ++ searchBranch searchChild state cell rest

def searchFuel : Nat → State → UInt16 → UInt8 → List Grid
  | 0, _, _, _ => []
  | fuel + 1, state, dirty, minBoxUnassigned =>
    let (ok, pState) := propagateWithDirty state dirty minBoxUnassigned
    if !ok then
      []
    else
      let cell := selectBranchCellFor minBoxUnassigned pState
      if cell == 81 then
        [extractSolution pState]
      else
        let childMinBox := if minBoxUnassigned == 81 then 81 else branchBoxLineMinUnassigned
        searchBranch (fun child => searchFuel fuel child (cellCandidates pState cell) childMinBox)
          pState cell (List.finRange 9)

def searchState (state : State) : List Grid :=
  searchFuel (progressMeasure state + 1) state 0x1FF (rootBoxLineMinUnassigned state)

def solve (puzzle : Grid) (limit : Nat) : Nat × Option Grid :=
  if limit == 0 then
    (0, none)
  else
    let (ok, state) := initState puzzle
    if !ok then
      (0, none)
    else
      let sols := (searchState state).take limit
      (sols.length, sols.head?)

private theorem searchBranch_congr (f g : State → List Grid) (state : State) (cell : UInt8)
    (ds : List (Fin 9))
    (heq : ∀ d ∈ ds, (assignCell state cell (UInt8.ofNat (d.val + 1))).1 = true →
      f (assignCell state cell (UInt8.ofNat (d.val + 1))).2 =
      g (assignCell state cell (UInt8.ofNat (d.val + 1))).2) :
    searchBranch f state cell ds = searchBranch g state cell ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    unfold searchBranch
    rcases ha : assignCell state cell (UInt8.ofNat (d.val + 1)) with ⟨ok, child⟩
    have hrest := ih (fun d' hd' => heq d' (by simp [hd']))
    cases ok with
    | false => simp [hrest]
    | true =>
      have hhead := heq d (by simp) (by rw [ha])
      rw [ha] at hhead
      simp [hhead, hrest]

private theorem searchFuel_eq_of_gt :
    ∀ (fuel1 fuel2 : Nat) (state : State) (dirty : UInt16) (minBoxUnassigned : UInt8),
      progressMeasure state < fuel1 → progressMeasure state < fuel2 →
      searchFuel fuel1 state dirty minBoxUnassigned = searchFuel fuel2 state dirty minBoxUnassigned
  | 0, _, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, _, h2 => by omega
  | fuel1 + 1, fuel2 + 1, state, dirty, minBoxUnassigned, h1, h2 => by
    unfold searchFuel
    rcases hp : propagateWithDirty state dirty minBoxUnassigned with ⟨ok, pState⟩
    cases ok with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h81 : (selectBranchCellFor minBoxUnassigned pState == 81) = true
      · simp [h81]
      · simp only [h81, Bool.false_eq_true, ↓reduceIte]
        have hpmLe : progressMeasure pState ≤ progressMeasure state := by
          have := propagateWithDirty_measure_le state dirty minBoxUnassigned
          rw [hp] at this; exact this
        have hlt81 : (selectBranchCellFor minBoxUnassigned pState).toNat < 81 := by
          have hle := selectBranchCellFor_le minBoxUnassigned pState
          have hne : (selectBranchCellFor minBoxUnassigned pState).toNat ≠ 81 := by
            intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
          omega
        let cellFin : Fin 81 := ⟨(selectBranchCellFor minBoxUnassigned pState).toNat, hlt81⟩
        have hcellByte : UInt8.ofNat cellFin.val = selectBranchCellFor minBoxUnassigned pState := by
          apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
        have hunass : hasCellBit pState.assigned cellFin = false :=
          selectBranchCellFor_unassigned minBoxUnassigned pState hlt81
        apply searchBranch_congr
        intro d _ hok
        rw [← hcellByte] at hok ⊢
        have hlt := assignCell_measure_lt pState cellFin (UInt8.ofNat (d.val + 1)) hunass hok
        exact searchFuel_eq_of_gt fuel1 fuel2 _ _ _ (by omega) (by omega)

theorem searchState_unfold (state : State) :
    searchState state =
      let (ok, pState) := propagateWithDirty state 0x1FF (rootBoxLineMinUnassigned state)
      if !ok then
        []
      else
        let cell := selectBranchCellFor (rootBoxLineMinUnassigned state) pState
        if cell == 81 then
          [extractSolution pState]
        else
          let childMinBox := if rootBoxLineMinUnassigned state == 81 then 81 else branchBoxLineMinUnassigned
          searchBranch (fun child => searchFuel (progressMeasure child + 1) child (cellCandidates pState cell) childMinBox)
            pState cell (List.finRange 9) := by
  unfold searchState
  rw [searchFuel]
  rcases hp : propagateWithDirty state 0x1FF (rootBoxLineMinUnassigned state) with ⟨ok, pState⟩
  cases ok with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h81 : (selectBranchCellFor (rootBoxLineMinUnassigned state) pState == 81) = true
    · simp [h81]
    · simp only [h81, Bool.false_eq_true, ↓reduceIte]
      have hpmLe : progressMeasure pState ≤ progressMeasure state := by
        have := propagateWithDirty_measure_le state 0x1FF (rootBoxLineMinUnassigned state)
        rw [hp] at this; exact this
      have hlt81 : (selectBranchCellFor (rootBoxLineMinUnassigned state) pState).toNat < 81 := by
        have hle := selectBranchCellFor_le (rootBoxLineMinUnassigned state) pState
        have hne : (selectBranchCellFor (rootBoxLineMinUnassigned state) pState).toNat ≠ 81 := by
          intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
        omega
      let cellFin : Fin 81 := ⟨(selectBranchCellFor (rootBoxLineMinUnassigned state) pState).toNat, hlt81⟩
      have hcellByte : UInt8.ofNat cellFin.val = selectBranchCellFor (rootBoxLineMinUnassigned state) pState := by
        apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
      have hunass : hasCellBit pState.assigned cellFin = false :=
        selectBranchCellFor_unassigned (rootBoxLineMinUnassigned state) pState hlt81
      apply searchBranch_congr
      intro d _ hok
      rw [← hcellByte] at hok ⊢
      have hlt := assignCell_measure_lt pState cellFin (UInt8.ofNat (d.val + 1)) hunass hok
      exact searchFuel_eq_of_gt (progressMeasure state) _ _ _ _ (by omega) (by omega)

private theorem searchBranch_mem_iff (f : State → List Grid) (state : State) (cell : UInt8)
    (ds : List (Fin 9)) (sol : Grid) :
    sol ∈ searchBranch f state cell ds ↔
      ∃ d ∈ ds, (assignCell state cell (UInt8.ofNat (d.val + 1))).1 = true ∧
        sol ∈ f (assignCell state cell (UInt8.ofNat (d.val + 1))).2 := by
  induction ds with
  | nil => simp [searchBranch]
  | cons d rest ih =>
    unfold searchBranch
    rcases ha : assignCell state cell (UInt8.ofNat (d.val + 1)) with ⟨ok, child⟩
    simp only [List.mem_append, ih, List.mem_cons]
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_or]
      constructor
      · rintro ⟨d', hd', hok, hmem⟩; exact ⟨d', Or.inr hd', hok, hmem⟩
      · rintro ⟨d', rfl | hd', hok, hmem⟩
        · rw [ha] at hok; cases hok
        · exact ⟨d', hd', hok, hmem⟩
    | true =>
      simp only [↓reduceIte]
      constructor
      · rintro (hhead | ⟨d', hd', hok, hmem⟩)
        · exact ⟨d, Or.inl rfl, by rw [ha], by rw [ha]; exact hhead⟩
        · exact ⟨d', Or.inr hd', hok, hmem⟩
      · rintro ⟨d', rfl | hd', hok, hmem⟩
        · left; rw [ha] at hmem; exact hmem
        · right; exact ⟨d', hd', hok, hmem⟩

private theorem searchFuel_sound (puzzle : Grid) :
    ∀ (fuel : Nat) (state : State) (dirty : UInt16) (minBoxUnassigned : UInt8),
      StateConsistent state → StateMatchesPuzzle puzzle state →
      ∀ sol ∈ searchFuel fuel state dirty minBoxUnassigned, ValidSolution puzzle sol ∧ SolutionFitsState sol state
  | 0, _, _, _, _, _, _, hmem => by simp [searchFuel] at hmem
  | fuel + 1, state, dirty, minBoxUnassigned, hcons, hmatch, sol, hmem => by
    unfold searchFuel at hmem
    rcases hp : propagateWithDirty state dirty minBoxUnassigned with ⟨ok, pState⟩
    rw [hp] at hmem
    cases ok with
    | false => simp at hmem
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
      have hpCons := propagateWithDirty_consistent puzzle state dirty minBoxUnassigned hcons hmatch
      rw [hp] at hpCons
      have hpSub : ∀ (d : Fin 9) (c : Fin 81),
          hasCellBit (pState.candidates d) c = true → hasCellBit (state.candidates d) c = true := by
        intro d c hc; have := propagateWithDirty_cand_subset state dirty minBoxUnassigned d c; rw [hp] at this; exact this hc
      by_cases h81 : (selectBranchCellFor minBoxUnassigned pState == 81) = true
      · simp only [h81, ↓reduceIte, List.mem_singleton] at hmem
        subst hmem
        have hEq81 : selectBranchCellFor minBoxUnassigned pState = 81 := by simpa using h81
        have hall : AllAssigned pState := (selectBranchCellFor_eq_81_iff_allAssigned minBoxUnassigned pState).mp hEq81
        have hno : hasContradiction pState = false := by
          have := propagateWithDirty_no_contradiction state dirty minBoxUnassigned (by rw [hp]); rw [hp] at this; exact this
        refine ⟨extractSolution_valid puzzle pState hpCons.1 hpCons.2 hall hno, ?_⟩
        exact solutionFitsState_of_cand_subset _ state pState hpSub
          (extractSolution_fits pState hpCons.1 hall hno)
      · simp only [h81, Bool.false_eq_true, ↓reduceIte] at hmem
        rw [searchBranch_mem_iff] at hmem
        obtain ⟨d, _, _, hchildMem⟩ := hmem
        have hcCons := assignCell_consistent pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d.val + 1)) hpCons.1
        have hcMatch := assignCell_matchesPuzzle puzzle pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d.val + 1)) hpCons.2
        have ⟨hvalid, hfitsChild⟩ := searchFuel_sound puzzle fuel _ _ _ hcCons hcMatch sol hchildMem
        refine ⟨hvalid, ?_⟩
        exact solutionFitsState_of_cand_subset sol state pState hpSub
          (solutionFitsState_of_cand_subset sol pState _
            (assignCell_cand_subset pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d.val + 1))) hfitsChild)

theorem searchState_sound (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state)
    (sol : Grid) (hmem : sol ∈ searchState state) :
    ValidSolution puzzle sol ∧ SolutionFitsState sol state :=
  searchFuel_sound puzzle (progressMeasure state + 1) state 0x1FF (rootBoxLineMinUnassigned state) hcons hmatch sol hmem

private theorem searchFuel_complete (puzzle solution : Grid) (hsol : ValidSolution puzzle solution) :
    ∀ (fuel : Nat) (state : State) (dirty : UInt16) (minBoxUnassigned : UInt8),
      progressMeasure state < fuel →
      StateConsistent state →
      SolutionFitsState solution state →
      solution ∈ searchFuel fuel state dirty minBoxUnassigned
  | 0, _, _, _, hfuel, _, _ => by omega
  | fuel + 1, state, dirty, minBoxUnassigned, hfuel, hcons, hfits => by
    unfold searchFuel
    have hp := propagateWithDirty_preserves puzzle solution state dirty minBoxUnassigned hsol hfits
    rcases hpeq : propagateWithDirty state dirty minBoxUnassigned with ⟨ok, pState⟩
    rw [hpeq] at hp
    dsimp only at hp
    have hok : ok = true := hp.1
    subst hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpCons : StateConsistent pState := by
      have hc := (propagateWithDirty_consistent (fun _ => 0) state dirty minBoxUnassigned hcons (fun _ h => absurd rfl h)).1
      rw [hpeq] at hc; exact hc
    by_cases h81 : (selectBranchCellFor minBoxUnassigned pState == 81) = true
    · simp only [h81, ↓reduceIte, List.mem_singleton]
      have hEq81 : selectBranchCellFor minBoxUnassigned pState = 81 := by simpa using h81
      have hall : AllAssigned pState := (selectBranchCellFor_eq_81_iff_allAssigned minBoxUnassigned pState).mp hEq81
      exact (extractSolution_eq_of_fits solution pState hpCons hall hp.2).symm
    · simp only [h81, Bool.false_eq_true, ↓reduceIte]
      rw [searchBranch_mem_iff]
      have hlt81 : (selectBranchCellFor minBoxUnassigned pState).toNat < 81 := by
        have hle := selectBranchCellFor_le minBoxUnassigned pState
        have hne : (selectBranchCellFor minBoxUnassigned pState).toNat ≠ 81 := by
          intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
        omega
      let cellFin : Fin 81 := ⟨(selectBranchCellFor minBoxUnassigned pState).toNat, hlt81⟩
      have hcellByte : UInt8.ofNat cellFin.val = selectBranchCellFor minBoxUnassigned pState := by
        apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
      have hunass : hasCellBit pState.assigned cellFin = false :=
        selectBranchCellFor_unassigned minBoxUnassigned pState hlt81
      obtain ⟨hdig, _⟩ := hp.2 cellFin
      let d : Fin 9 := ⟨(solution cellFin).toNat - 1, by omega⟩
      have hdEq : UInt8.ofNat (d.val + 1) = solution cellFin := by
        apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [d]; omega
      have ha := assignCell_preserves puzzle solution pState cellFin hsol hp.2
      rw [hcellByte, ← hdEq] at ha
      have hpmLe : progressMeasure pState ≤ progressMeasure state := by
        have := propagateWithDirty_measure_le state dirty minBoxUnassigned; rw [hpeq] at this; exact this
      have hpmLt : progressMeasure (assignCell pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d.val + 1))).2 <
          progressMeasure pState := by
        rw [← hcellByte]
        exact assignCell_measure_lt pState cellFin (UInt8.ofNat (d.val + 1)) hunass (by rw [hcellByte]; exact ha.1)
      refine ⟨d, List.mem_finRange d, ha.1, ?_⟩
      exact searchFuel_complete puzzle solution hsol fuel _ _ _ (by omega)
        (assignCell_consistent pState _ _ hpCons) ha.2

theorem searchState_complete (puzzle solution : Grid) (state : State)
    (hsol : ValidSolution puzzle solution) (hcons : StateConsistent state)
    (hfits : SolutionFitsState solution state) :
    solution ∈ searchState state :=
  searchFuel_complete puzzle solution hsol (progressMeasure state + 1) state 0x1FF (rootBoxLineMinUnassigned state) (by omega) hcons hfits

private theorem assignCell_solution_eq (state : State) (cell : Fin 81) (d : Fin 9) (sol : Grid)
    (hok : (assignCell state (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).1 = true)
    (hfits : SolutionFitsState sol (assignCell state (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).2) :
    sol cell = UInt8.ofNat (d.val + 1) := by
  obtain ⟨hdig, hcand⟩ := hfits cell
  have hcellNat : (UInt8.ofNat cell.val).toNat = cell.val := by rw [UInt8.toNat_ofNat']; omega
  have hcellLt : (UInt8.ofNat cell.val).toNat < 81 := by omega
  have hcellEq : (⟨(UInt8.ofNat cell.val).toNat, hcellLt⟩ : Fin 81) = cell := by ext; exact hcellNat
  have hdNat : (UInt8.ofNat (d.val + 1)).toNat = d.val + 1 := by rw [UInt8.toNat_ofNat']; omega
  have hdRange : 1 ≤ (UInt8.ofNat (d.val + 1)).toNat ∧ (UInt8.ofNat (d.val + 1)).toNat ≤ 9 := by omega
  unfold assignCell at hok hcand
  simp only [dite_eq_left hcellLt, dite_eq_left hdRange] at hok hcand
  rw [hcellEq] at hok hcand
  split at hok
  · rename_i hnz
    simp only [hnz, ↓reduceIte] at hcand
    have hdFinEq : (⟨(sol cell).toNat - 1, by omega⟩ : Fin 9) =
        ⟨(UInt8.ofNat (d.val + 1)).toNat - 1, by omega⟩ := by
      by_cases h : (⟨(sol cell).toNat - 1, by omega⟩ : Fin 9) =
          ⟨(UInt8.ofNat (d.val + 1)).toNat - 1, by omega⟩
      · exact h
      · simp only [h, ↓reduceIte] at hcand
        unfold hasCellBit bandVecAnd bandVecNot at hcand
        have hlt32 : cellBitPos cell < 32 := by unfold cellBitPos; omega
        have hm : hasCellBit (cellMask cell) cell = true := by rw [cellMask_hasCellBit]; simp
        unfold hasCellBit at hm
        simp [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not,
          BitVec.getLsbD_not, decide_eq_true hlt32, hm] at hcand
    apply uint8_eq_of_toNat
    have hv := congrArg Fin.val hdFinEq
    dsimp only at hv
    omega
  · cases hok

private theorem searchFuel_nodup (puzzle : Grid) :
    ∀ (fuel : Nat) (state : State) (dirty : UInt16) (minBoxUnassigned : UInt8),
      StateConsistent state → StateMatchesPuzzle puzzle state →
      (searchFuel fuel state dirty minBoxUnassigned).Nodup
  | 0, _, _, _, _, _ => by simp [searchFuel]
  | fuel + 1, state, dirty, minBoxUnassigned, hcons, hmatch => by
    unfold searchFuel
    rcases hp : propagateWithDirty state dirty minBoxUnassigned with ⟨ok, pState⟩
    cases ok with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hpCons := propagateWithDirty_consistent puzzle state dirty minBoxUnassigned hcons hmatch
      rw [hp] at hpCons
      by_cases h81 : (selectBranchCellFor minBoxUnassigned pState == 81) = true
      · simp [h81]
      · simp only [h81, Bool.false_eq_true, ↓reduceIte]
        have hlt81 : (selectBranchCellFor minBoxUnassigned pState).toNat < 81 := by
          have hle := selectBranchCellFor_le minBoxUnassigned pState
          have hne : (selectBranchCellFor minBoxUnassigned pState).toNat ≠ 81 := by
            intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
          omega
        let cellFin : Fin 81 := ⟨(selectBranchCellFor minBoxUnassigned pState).toNat, hlt81⟩
        have hcellByte : UInt8.ofNat cellFin.val = selectBranchCellFor minBoxUnassigned pState := by
          apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
        let childMinBox := if minBoxUnassigned == 81 then 81 else branchBoxLineMinUnassigned
        suffices hbranch : ∀ (ds : List (Fin 9)), ds.Nodup →
            (searchBranch (fun child => searchFuel fuel child (cellCandidates pState (selectBranchCellFor minBoxUnassigned pState)) childMinBox)
              pState (selectBranchCellFor minBoxUnassigned pState) ds).Nodup by
          exact hbranch (List.finRange 9) (List.nodup_finRange 9)
        intro ds hnd
        induction ds with
        | nil => simp [searchBranch]
        | cons d rest ih =>
          have ⟨hdNotMem, hndRest⟩ := List.nodup_cons.mp hnd
          unfold searchBranch
          rcases ha : assignCell pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d.val + 1)) with ⟨aok, child⟩
          cases aok with
          | false => simp [ih hndRest]
          | true =>
            simp only [↓reduceIte]
            rw [List.nodup_append]
            have hcCons : StateConsistent child := by
              have h := assignCell_consistent pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d.val + 1)) hpCons.1
              rw [ha] at h; exact h
            have hcMatch : StateMatchesPuzzle puzzle child := by
              have h := assignCell_matchesPuzzle puzzle pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d.val + 1)) hpCons.2
              rw [ha] at h; exact h
            refine ⟨searchFuel_nodup puzzle fuel child _ _ hcCons hcMatch, ih hndRest, ?_⟩
            intro sol1 h1 sol2 h2 heq
            subst heq
            rw [searchBranch_mem_iff] at h2
            obtain ⟨d2, hd2Mem, ha2Ok, h2Mem⟩ := h2
            have hfits1 := (searchFuel_sound puzzle fuel child _ _ hcCons hcMatch sol1 h1).2
            have hc2Cons := assignCell_consistent pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d2.val + 1)) hpCons.1
            have hc2Match := assignCell_matchesPuzzle puzzle pState (selectBranchCellFor minBoxUnassigned pState) (UInt8.ofNat (d2.val + 1)) hpCons.2
            have hfits2 := (searchFuel_sound puzzle fuel _ _ _ hc2Cons hc2Match sol1 h2Mem).2
            have hval1 : sol1 cellFin = UInt8.ofNat (d.val + 1) := by
              apply assignCell_solution_eq pState cellFin d sol1
              · rw [hcellByte, ha]
              · rw [hcellByte, ha]; exact hfits1
            have hval2 : sol1 cellFin = UInt8.ofNat (d2.val + 1) := by
              apply assignCell_solution_eq pState cellFin d2 sol1
              · rw [hcellByte]; exact ha2Ok
              · rw [hcellByte]; exact hfits2
            have hdEq : d = d2 := by
              ext
              have htoNat : (UInt8.ofNat (d.val + 1)).toNat = (UInt8.ofNat (d2.val + 1)).toNat := by
                rw [← hval1, hval2]
              rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at htoNat
              omega
            subst hdEq
            exact hdNotMem hd2Mem

theorem searchState_nodup (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    (searchState state).Nodup :=
  searchFuel_nodup puzzle (progressMeasure state + 1) state 0x1FF (rootBoxLineMinUnassigned state) hcons hmatch

theorem solve_sound (puzzle : Grid) (limit : Nat) (sol : Grid)
    (h : (solve puzzle limit).2 = some sol) :
    ValidSolution puzzle sol := by
  unfold solve at h
  by_cases hlim : (limit == 0) = true
  · simp [hlim] at h
  · simp only [hlim, Bool.false_eq_true, ↓reduceIte] at h
    rcases hi : initState puzzle with ⟨ok, state⟩
    rw [hi] at h
    cases ok with
    | false => simp at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hcons := initState_consistent puzzle (by rw [hi])
      rw [hi] at hcons
      have hmemTake : sol ∈ (searchState state).take limit := List.mem_of_head? h
      have hmem : sol ∈ searchState state := List.mem_of_mem_take hmemTake
      exact (searchState_sound puzzle state hcons.1 hcons.2 sol hmem).1

theorem solve_complete (puzzle solution : Grid) (limit : Nat) (hlim : 0 < limit)
    (hsol : ValidSolution puzzle solution) :
    1 ≤ (solve puzzle limit).1 ∧
    ∃ out : Grid, (solve puzzle limit).2 = some out ∧ ValidSolution puzzle out := by
  unfold solve
  have hlimF : (limit == 0) = false := by simp; omega
  simp only [hlimF, Bool.false_eq_true, ↓reduceIte]
  have hi := initState_complete puzzle solution hsol
  rcases hieq : initState puzzle with ⟨ok, state⟩
  rw [hieq] at hi
  dsimp only at hi
  have hok : ok = true := hi.1
  subst hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hcons := initState_consistent puzzle (by rw [hieq])
  rw [hieq] at hcons
  have hmem : solution ∈ searchState state := searchState_complete puzzle solution state hsol hcons.1 hi.2
  have hne : searchState state ≠ [] := fun hemp => by rw [hemp] at hmem; cases hmem
  cases hs : searchState state with
  | nil => exact absurd hs hne
  | cons first rest =>
    cases limit with
    | zero => omega
    | succ n =>
      simp only [List.take_succ_cons, List.length_cons, List.head?_cons]
      refine ⟨by omega, first, rfl, ?_⟩
      exact (searchState_sound puzzle state hcons.1 hcons.2 first (by rw [hs]; simp)).1

theorem solve_zero_iff_unsolvable (puzzle : Grid) (limit : Nat) (hlim : 0 < limit) :
    (solve puzzle limit).1 = 0 ↔ ¬∃ solution : Grid, ValidSolution puzzle solution := by
  constructor
  · intro h0 ⟨sol, hsol⟩
    have hge := (solve_complete puzzle sol limit hlim hsol).1
    omega
  · intro hnone
    unfold solve
    have hlimF : (limit == 0) = false := by simp; omega
    simp only [hlimF, Bool.false_eq_true, ↓reduceIte]
    rcases hi : initState puzzle with ⟨ok, state⟩
    cases ok with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcons := initState_consistent puzzle (by rw [hi])
      rw [hi] at hcons
      cases hs : searchState state with
      | nil => simp
      | cons first rest =>
        exfalso
        apply hnone
        exact ⟨first, (searchState_sound puzzle state hcons.1 hcons.2 first (by rw [hs]; simp)).1⟩

theorem solve_unique_iff (puzzle : Grid) :
    (solve puzzle 2).1 = 1 ↔
      ∃ solution : Grid, ValidSolution puzzle solution ∧
        ∀ other : Grid, ValidSolution puzzle other → other = solution := by
  constructor
  · intro h1
    unfold solve at h1
    have h2ne : ((2 : Nat) == 0) = false := rfl
    simp only [h2ne, Bool.false_eq_true, ↓reduceIte] at h1
    rcases hi : initState puzzle with ⟨ok, state⟩
    rw [hi] at h1
    cases ok with
    | false => simp at h1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
      have hcons := initState_consistent puzzle (by rw [hi])
      rw [hi] at hcons
      cases hs : searchState state with
      | nil => rw [hs] at h1; simp at h1
      | cons first rest =>
        cases rest with
        | nil =>
          refine ⟨first, (searchState_sound puzzle state hcons.1 hcons.2 first (by rw [hs]; simp)).1, ?_⟩
          intro other hother
          have hinit := initState_complete puzzle other hother
          rw [hi] at hinit
          have hmem := searchState_complete puzzle other state hother hcons.1 hinit.2
          rw [hs, List.mem_singleton] at hmem
          exact hmem
        | cons second tail =>
          rw [hs] at h1; simp at h1
  · rintro ⟨sol, hsol, huniq⟩
    unfold solve
    have h2ne : ((2 : Nat) == 0) = false := rfl
    simp only [h2ne, Bool.false_eq_true, ↓reduceIte]
    have hinit := initState_complete puzzle sol hsol
    rcases hi : initState puzzle with ⟨ok, state⟩
    rw [hi] at hinit
    dsimp only at hinit
    have hok : ok = true := hinit.1
    subst hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcons := initState_consistent puzzle (by rw [hi])
    rw [hi] at hcons
    have hmem := searchState_complete puzzle sol state hsol hcons.1 hinit.2
    have hnd := searchState_nodup puzzle state hcons.1 hcons.2
    cases hs : searchState state with
    | nil => rw [hs] at hmem; cases hmem
    | cons first rest =>
      cases rest with
      | nil => simp
      | cons second tail =>
        exfalso
        have h1valid := (searchState_sound puzzle state hcons.1 hcons.2 first (by rw [hs]; simp)).1
        have h2valid := (searchState_sound puzzle state hcons.1 hcons.2 second (by rw [hs]; simp)).1
        have h1eq : first = sol := huniq first h1valid
        have h2eq : second = sol := huniq second h2valid
        rw [hs] at hnd
        have hne := (List.nodup_cons.mp hnd).1
        apply hne
        rw [h1eq, ← h2eq]; simp

theorem solve_unique_solution (puzzle solution : Grid)
    (huniq : (solve puzzle 2).1 = 1) (hsol : ValidSolution puzzle solution) :
    (solve puzzle 2).2 = some solution := by
  obtain ⟨u, _, hu⟩ := (solve_unique_iff puzzle).mp huniq
  obtain ⟨_, out, hout, hvalid⟩ := solve_complete puzzle solution 2 (by omega) hsol
  rw [hout, hu out hvalid, hu solution hsol]

end Qedoku
