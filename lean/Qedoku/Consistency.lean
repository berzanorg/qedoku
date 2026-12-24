import Qedoku.Fixpoint
import Qedoku.Branch

namespace Qedoku

def cellDigit (state : State) (cell : UInt8) : UInt8 :=
  let mask := cellCandidates state cell
  if mask == 0 then 0 else ctz16 mask + 1

def extractSolution (state : State) : Grid :=
  fun cell => cellDigit state (UInt8.ofNat cell.val)

def StateConsistent (state : State) : Prop :=
  (∀ cell : Fin 81, hasCellBit state.assigned cell = true →
    ∀ d1 d2 : Fin 9,
      hasCellBit (state.candidates d1) cell = true →
      hasCellBit (state.candidates d2) cell = true → d1 = d2) ∧
  (∀ cell other : Fin 81, hasCellBit state.assigned cell = true →
    isPeer cell other = true →
    ∀ d : Fin 9,
      hasCellBit (state.candidates d) cell = true →
      hasCellBit (state.candidates d) other = false)

def StateMatchesPuzzle (puzzle : Grid) (state : State) : Prop :=
  ∀ cell : Fin 81, puzzle cell ≠ 0 →
    ∀ d : Fin 9,
      hasCellBit (state.candidates d) cell = true →
      UInt8.ofNat (d.val + 1) = puzzle cell

private theorem stateConsistent_of_cand_subset (prev next : State)
    (hass : next.assigned = prev.assigned)
    (hsub : ∀ (d : Fin 9) (c : Fin 81),
      hasCellBit (next.candidates d) c = true → hasCellBit (prev.candidates d) c = true)
    (hcons : StateConsistent prev) :
    StateConsistent next := by
  refine ⟨?_, ?_⟩
  · intro cell hcell d1 d2 hd1 hd2
    rw [hass] at hcell
    exact hcons.1 cell hcell d1 d2 (hsub d1 cell hd1) (hsub d2 cell hd2)
  · intro cell other hcell hpeer d hd
    rw [hass] at hcell
    have hprev := hcons.2 cell other hcell hpeer d (hsub d cell hd)
    cases hn : hasCellBit (next.candidates d) other with
    | false => rfl
    | true =>
      have hp := hsub d other hn
      rw [hprev] at hp; cases hp

private theorem stateMatchesPuzzle_of_cand_subset (puzzle : Grid) (prev next : State)
    (hsub : ∀ (d : Fin 9) (c : Fin 81),
      hasCellBit (next.candidates d) c = true → hasCellBit (prev.candidates d) c = true)
    (hmatch : StateMatchesPuzzle puzzle prev) :
    StateMatchesPuzzle puzzle next := by
  intro cell hnz d hd
  exact hmatch cell hnz d (hsub d cell hd)

theorem initialState_consistent : StateConsistent initialState := by
  refine ⟨?_, ?_⟩ <;> intro cell
  · intro hass; unfold initialState zeroBandVec hasCellBit at hass; simp at hass
  · intro _ hass; unfold initialState zeroBandVec hasCellBit at hass; simp at hass

theorem assignCell_cand_subset (state : State) (cell digit : UInt8) (d : Fin 9)
    (c : Fin 81) (h : hasCellBit ((assignCell state cell digit).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true := by
  unfold assignCell at h
  split at h
  · rename_i hcell
    split at h
    · rename_i hdigit
      dsimp only at h
      split at h
      · rename_i hnz
        dsimp only at h
        by_cases hdeq : d = ⟨digit.toNat - 1, by omega⟩
        · simp only [hdeq, ↓reduceIte] at h
          unfold hasCellBit bandVecOr bandVecAnd bandVecNot at h
          rw [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at h
          rcases h with hleft | hmask
          · rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_and,
              BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_true] at hleft
            rw [hdeq]; exact hleft.1.1
          · have hm : hasCellBit (cellMask ⟨cell.toNat, hcell⟩) c = true := hmask
            rw [cellMask_hasCellBit, decide_eq_true_eq] at hm
            subst hm
            rw [hdeq]
            exact hasCellBit_of_vecNonZero_and_cellMask _ _ hnz
        · simp only [hdeq, ↓reduceIte] at h
          unfold hasCellBit bandVecAnd at h
          rw [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at h
          exact h.1
      · exact h
    · exact h
  · exact h

theorem assignCell_consistent (state : State) (cell digit : UInt8)
    (hcons : StateConsistent state) :
    StateConsistent (assignCell state cell digit).2 := by
  unfold assignCell
  split
  · rename_i hcell
    split
    · rename_i hdigit
      dsimp only
      split
      · rename_i hnz
        let cellFin : Fin 81 := ⟨cell.toNat, hcell⟩
        let digitFin : Fin 9 := ⟨digit.toNat - 1, by omega⟩
        dsimp only
        have hsub : ∀ (d : Fin 9) (c : Fin 81),
            hasCellBit (if d = digitFin then
              bandVecOr (bandVecAnd (bandVecAnd (state.candidates d) (bandVecNot (cellMask cellFin)))
                (peerClearMask cellFin)) (cellMask cellFin)
            else bandVecAnd (state.candidates d) (bandVecNot (cellMask cellFin))) c = true →
            hasCellBit (state.candidates d) c = true := by
          intro d c hc
          have h := assignCell_cand_subset state cell digit d c
          unfold assignCell at h
          simp only [dite_eq_left hcell, dite_eq_left hdigit, hnz, ↓reduceIte] at h
          exact h hc
        have hnotDigitAtCell : ∀ d : Fin 9, d ≠ digitFin →
            hasCellBit (bandVecAnd (state.candidates d) (bandVecNot (cellMask cellFin))) cellFin = false := by
          intro d _
          unfold hasCellBit bandVecAnd bandVecNot
          have hlt32 : cellBitPos cellFin < 32 := by unfold cellBitPos; omega
          have hm : hasCellBit (cellMask cellFin) cellFin = true := by
            rw [cellMask_hasCellBit]; simp
          unfold hasCellBit at hm
          simp [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not,
            BitVec.getLsbD_not, decide_eq_true hlt32, hm]
        refine ⟨?_, ?_⟩
        · intro c hc d1 d2 hd1 hd2
          by_cases hceq : c = cellFin
          · subst hceq
            have h1 : d1 = digitFin := by
              by_cases h : d1 = digitFin
              · exact h
              · dsimp only [digitFin, cellFin] at h ⊢
                simp only [h, ↓reduceIte] at hd1
                rw [hnotDigitAtCell d1 h] at hd1; cases hd1
            have h2 : d2 = digitFin := by
              by_cases h : d2 = digitFin
              · exact h
              · dsimp only [digitFin, cellFin] at h ⊢
                simp only [h, ↓reduceIte] at hd2
                rw [hnotDigitAtCell d2 h] at hd2; cases hd2
            rw [h1, h2]
          · have hassPrev : hasCellBit state.assigned c = true := by
              unfold hasCellBit bandVecOr at hc
              rw [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hc
              rcases hc with hp | hm
              · exact hp
              · have hm' : hasCellBit (cellMask cellFin) c = true := hm
                rw [cellMask_hasCellBit, decide_eq_true_eq] at hm'
                exact absurd hm'.symm hceq
            exact hcons.1 c hassPrev d1 d2 (hsub d1 c hd1) (hsub d2 c hd2)
        · intro c other hc hpeer d hd
          by_cases hceq : c = cellFin
          · subst hceq
            have hdEq : d = digitFin := by
              by_cases h : d = digitFin
              · exact h
              · dsimp only [digitFin, cellFin] at h ⊢
                simp only [h, ↓reduceIte] at hd
                rw [hnotDigitAtCell d h] at hd; cases hd
            subst hdEq
            dsimp only [digitFin, cellFin] at hpeer ⊢
            simp only [↓reduceIte]
            have hne : cellFin ≠ other := by
              unfold isPeer at hpeer
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpeer
              exact hpeer.1
            have hm : hasCellBit (cellMask cellFin) other = false := by
              rw [cellMask_hasCellBit]; simp [hne]
            have hp : hasCellBit (peerClearMask cellFin) other = false := by
              rw [peerClearMask_hasCellBit, hpeer]; rfl
            unfold hasCellBit at hm hp
            dsimp only [cellFin] at hm hp
            unfold hasCellBit bandVecOr bandVecAnd
            simp [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and,
              BitVec.getLsbD_and, hm, hp]
          · have hassPrev : hasCellBit state.assigned c = true := by
              unfold hasCellBit bandVecOr at hc
              rw [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hc
              rcases hc with hp | hm
              · exact hp
              · have hm' : hasCellBit (cellMask cellFin) c = true := hm
                rw [cellMask_hasCellBit, decide_eq_true_eq] at hm'
                exact absurd hm'.symm hceq
            have hprev := hcons.2 c other hassPrev hpeer d (hsub d c hd)
            cases hn : hasCellBit _ other with
            | false => rfl
            | true =>
              have hp := hsub d other hn
              rw [hprev] at hp; cases hp
      · exact hcons
    · exact hcons
  · exact hcons

theorem assignCell_matchesPuzzle (puzzle : Grid) (state : State) (cell digit : UInt8)
    (hmatch : StateMatchesPuzzle puzzle state) :
    StateMatchesPuzzle puzzle (assignCell state cell digit).2 :=
  stateMatchesPuzzle_of_cand_subset puzzle state _ (assignCell_cand_subset state cell digit) hmatch

theorem initState_consistent (puzzle : Grid) (hok : (initState puzzle).1 = true) :
    StateConsistent (initState puzzle).2 ∧ StateMatchesPuzzle puzzle (initState puzzle).2 := by
  unfold initState at hok ⊢
  suffices h : ∀ (cells : List (Fin 81)) (acc : Bool × State),
      acc.1 = true →
      StateConsistent acc.2 →
      (∀ c : Fin 81, c ∉ cells → puzzle c ≠ 0 → ∀ d : Fin 9,
        hasCellBit (acc.2.candidates d) c = true → UInt8.ofNat (d.val + 1) = puzzle c) →
      let res := cells.foldl (fun a cell => initStep a cell (puzzle cell)) acc
      res.1 = true →
      StateConsistent res.2 ∧
      (∀ c : Fin 81, puzzle c ≠ 0 → ∀ d : Fin 9,
        hasCellBit (res.2.candidates d) c = true → UInt8.ofNat (d.val + 1) = puzzle c) by
    exact h (List.finRange 81) (true, initialState) rfl initialState_consistent
      (fun c hnot => absurd (List.mem_finRange c) hnot) hok
  intro cells
  induction cells with
  | nil =>
    intro acc _ hcons hmatch
    dsimp only
    intro _
    exact ⟨hcons, fun c hnz d hd => hmatch c (by simp) hnz d hd⟩
  | cons cell rest ih =>
    intro acc hacc hcons hmatch
    dsimp only
    intro hres
    rw [List.foldl_cons] at hres ⊢
    by_cases hclue : puzzle cell == 0
    · have hstep : initStep acc cell (puzzle cell) = acc := by
        unfold initStep; simp [hacc, hclue]
      rw [hstep] at hres ⊢
      have hzero : puzzle cell = 0 := by simpa using hclue
      apply ih acc hacc hcons _ hres
      intro c hnot hnz d hd
      have hne : c ≠ cell := by intro heq; subst heq; exact hnz hzero
      exact hmatch c (by simp [hne, hnot]) hnz d hd
    · have hstep : initStep acc cell (puzzle cell) =
          assignCell acc.2 (UInt8.ofNat cell.val) (puzzle cell) := by
        unfold initStep; simp [hacc, hclue]
      rw [hstep] at hres ⊢
      have hnextOk : (assignCell acc.2 (UInt8.ofNat cell.val) (puzzle cell)).1 = true := by
        cases ha : (assignCell acc.2 (UInt8.ofNat cell.val) (puzzle cell)).1 with
        | true => rfl
        | false =>
          exfalso
          have hfalse : ∀ (xs : List (Fin 81)) (a : Bool × State),
              a.1 = false → (xs.foldl (fun a c => initStep a c (puzzle c)) a).1 = false := by
            intro xs
            induction xs with
            | nil => intro a hf; exact hf
            | cons x xs' ih' =>
              intro a hf; rw [List.foldl_cons]; apply ih'; unfold initStep; simp [hf]
          have := hfalse rest _ ha
          rw [hres] at this; cases this
      have hnextCons := assignCell_consistent acc.2 (UInt8.ofNat cell.val) (puzzle cell) hcons
      apply ih _ hnextOk hnextCons _ hres
      intro c hnot hnz d hd
      by_cases hceq : c = cell
      · subst hceq
        unfold assignCell at hnextOk hd
        have hcellNat : (UInt8.ofNat c.val).toNat = c.val := by rw [UInt8.toNat_ofNat']; omega
        have hcellLt : (UInt8.ofNat c.val).toNat < 81 := by omega
        have hcellEq : (⟨(UInt8.ofNat c.val).toNat, hcellLt⟩ : Fin 81) = c := by
          ext; exact hcellNat
        simp only [dite_eq_left hcellLt] at hnextOk hd
        split at hnextOk
        · rename_i hdigit
          simp only [dite_eq_left hdigit] at hd
          rw [hcellEq] at hnextOk hd
          split at hnextOk
          · rename_i hnz'
            simp only [hnz', ↓reduceIte] at hd
            by_cases hdeq : d = ⟨(puzzle c).toNat - 1, by omega⟩
            · apply uint8_eq_of_toNat
              rw [UInt8.toNat_ofNat', hdeq]; dsimp only; omega
            · simp only [hdeq, ↓reduceIte] at hd
              unfold hasCellBit bandVecAnd bandVecNot at hd
              have hlt32 : cellBitPos c < 32 := by unfold cellBitPos; omega
              have hm : hasCellBit (cellMask c) c = true := by
                rw [cellMask_hasCellBit]; simp
              unfold hasCellBit at hm
              simp [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not,
                BitVec.getLsbD_not, decide_eq_true hlt32, hm] at hd
          · cases hnextOk
        · cases hnextOk
      · have hprev := assignCell_cand_subset acc.2 (UInt8.ofNat cell.val) (puzzle cell) d c hd
        exact hmatch c (by simp [hceq, hnot]) hnz d hprev

theorem stepNakedSingle_consistent (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    StateConsistent (stepNakedSingle state).2 ∧ StateMatchesPuzzle puzzle (stepNakedSingle state).2 := by
  unfold stepNakedSingle
  split
  · exact ⟨hcons, hmatch⟩
  · dsimp only
    split
    · exact ⟨hcons, hmatch⟩
    · split
      · exact ⟨hcons, hmatch⟩
      · rcases h : assignCell state _ _ with ⟨ok, nextState⟩
        have ha : StateConsistent nextState ∧ StateMatchesPuzzle puzzle nextState := by
          have hc := assignCell_consistent state (findFirstCell (scanNakedSingles state))
            (ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state))) + 1) hcons
          have hm := assignCell_matchesPuzzle puzzle state (findFirstCell (scanNakedSingles state))
            (ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state))) + 1) hmatch
          rw [h] at hc hm
          exact ⟨hc, hm⟩
        cases ok <;> exact ha

private theorem tryHiddenSingleDigit_consistent (puzzle : Grid) (acc : StepStatus × State)
    (digit : UInt8) (hcons : StateConsistent acc.2) (hmatch : StateMatchesPuzzle puzzle acc.2) :
    StateConsistent (tryHiddenSingleDigit acc digit).2 ∧
    StateMatchesPuzzle puzzle (tryHiddenSingleDigit acc digit).2 := by
  unfold tryHiddenSingleDigit
  split
  · exact ⟨hcons, hmatch⟩
  · split
    · dsimp only
      split
      · exact ⟨hcons, hmatch⟩
      · rcases h : assignCell acc.2 _ digit with ⟨ok, nextState⟩
        have ha : StateConsistent nextState ∧ StateMatchesPuzzle puzzle nextState := by
          have hc := assignCell_consistent acc.2
            (findFirstCell (scanHiddenSinglesForDigit (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned))
            digit hcons
          have hm := assignCell_matchesPuzzle puzzle acc.2
            (findFirstCell (scanHiddenSinglesForDigit (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned))
            digit hmatch
          rw [h] at hc hm
          exact ⟨hc, hm⟩
        cases ok <;> exact ha
    · exact ⟨hcons, hmatch⟩

theorem stepHiddenSingle_consistent (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    StateConsistent (stepHiddenSingle state).2 ∧ StateMatchesPuzzle puzzle (stepHiddenSingle state).2 := by
  unfold stepHiddenSingle
  split
  · exact ⟨hcons, hmatch⟩
  · suffices h : ∀ (ds : List (Fin 9)) (acc : StepStatus × State),
        StateConsistent acc.2 → StateMatchesPuzzle puzzle acc.2 →
        let res := ds.foldl (fun a d => tryHiddenSingleDigit a (UInt8.ofNat (d.val + 1))) acc
        StateConsistent res.2 ∧ StateMatchesPuzzle puzzle res.2 by
      exact h (List.finRange 9) (.done, state) hcons hmatch
    intro ds
    induction ds with
    | nil => intro acc hc hm; exact ⟨hc, hm⟩
    | cons d rest ih =>
      intro acc hc hm
      rw [List.foldl_cons]
      have h1 := tryHiddenSingleDigit_consistent puzzle acc (UInt8.ofNat (d.val + 1)) hc hm
      exact ih _ h1.1 h1.2

theorem applyBoxLineDigit_consistent (puzzle : Grid) (acc : Bool × State) (digit : UInt8)
    (hcons : StateConsistent acc.2) (hmatch : StateMatchesPuzzle puzzle acc.2) :
    StateConsistent (applyBoxLineDigit acc digit).2 ∧
    StateMatchesPuzzle puzzle (applyBoxLineDigit acc digit).2 := by
  unfold applyBoxLineDigit
  split
  · rename_i hdigit
    dsimp only
    have hsub : ∀ (d : Fin 9) (c : Fin 81),
        hasCellBit (if d = ⟨digit.toNat - 1, by omega⟩ then
          reduceBoxLineForDigit (acc.2.candidates ⟨digit.toNat - 1, by omega⟩)
        else acc.2.candidates d) c = true →
        hasCellBit (acc.2.candidates d) c = true := by
      intro d c hc
      by_cases hdeq : d = ⟨digit.toNat - 1, by omega⟩
      · simp only [hdeq, ↓reduceIte] at hc
        rw [hdeq]
        exact reduceBoxLineForDigit_subset _ c hc
      · simp only [hdeq, ↓reduceIte] at hc
        exact hc
    exact ⟨stateConsistent_of_cand_subset acc.2 _ rfl hsub hcons,
      stateMatchesPuzzle_of_cand_subset puzzle acc.2 _ hsub hmatch⟩
  · exact ⟨hcons, hmatch⟩

theorem stepBoxLine_consistent (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    StateConsistent (stepBoxLine state).2 ∧ StateMatchesPuzzle puzzle (stepBoxLine state).2 := by
  unfold stepBoxLine
  split
  · exact ⟨hcons, hmatch⟩
  · suffices h : ∀ (ds : List (Fin 9)) (acc : Bool × State),
        StateConsistent acc.2 → StateMatchesPuzzle puzzle acc.2 →
        let res := ds.foldl (fun a d => applyBoxLineDigit a (UInt8.ofNat (d.val + 1))) acc
        StateConsistent res.2 ∧ StateMatchesPuzzle puzzle res.2 by
      have hfold := h (List.finRange 9) (false, state) hcons hmatch
      dsimp only at hfold ⊢
      split
      · exact hfold
      · split
        · exact hfold
        · exact hfold
    intro ds
    induction ds with
    | nil => intro acc hc hm; exact ⟨hc, hm⟩
    | cons d rest ih =>
      intro acc hc hm
      rw [List.foldl_cons]
      have h1 := applyBoxLineDigit_consistent puzzle acc (UInt8.ofNat (d.val + 1)) hc hm
      exact ih _ h1.1 h1.2

theorem stepPropagate_consistent (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    StateConsistent (stepPropagate state).2 ∧ StateMatchesPuzzle puzzle (stepPropagate state).2 := by
  unfold stepPropagate
  have hn := stepNakedSingle_consistent puzzle state hcons hmatch
  rcases hns : stepNakedSingle state with ⟨ns, nst⟩
  rw [hns] at hn
  dsimp only at hn ⊢
  cases ns with
  | progress => exact hn
  | contradiction => exact hn
  | done =>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hh := stepHiddenSingle_consistent puzzle nst hn.1 hn.2
    rcases hhs : stepHiddenSingle nst with ⟨hs, hst⟩
    rw [hhs] at hh
    dsimp only at hh ⊢
    cases hs with
    | progress => exact hh
    | contradiction => exact hh
    | done =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact stepBoxLine_consistent puzzle hst hh.1 hh.2

private theorem propagateFuel_consistent (puzzle : Grid) :
    ∀ (fuel : Nat) (state : State),
      StateConsistent state → StateMatchesPuzzle puzzle state →
      StateConsistent (propagateFuel fuel state).2 ∧
      StateMatchesPuzzle puzzle (propagateFuel fuel state).2
  | 0, _, hcons, hmatch => ⟨hcons, hmatch⟩
  | fuel + 1, state, hcons, hmatch => by
    unfold propagateFuel
    have hstep := stepPropagate_consistent puzzle state hcons hmatch
    rcases h : stepPropagate state with ⟨st, nextState⟩
    rw [h] at hstep
    cases st with
    | progress => exact propagateFuel_consistent puzzle fuel nextState hstep.1 hstep.2
    | done => exact hstep
    | contradiction => exact hstep

theorem propagate_consistent (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    StateConsistent (propagate state).2 ∧ StateMatchesPuzzle puzzle (propagate state).2 :=
  propagateFuel_consistent puzzle (progressMeasure state + 1) state hcons hmatch

private theorem exists_cand_of_no_contradiction (state : State)
    (hno : hasContradiction state = false) (cell : Fin 81) :
    ∃ d : Fin 9, hasCellBit (state.candidates d) cell = true := by
  unfold hasContradiction candidateCounts at hno
  simp only [vecNonZero, bne_eq_false_iff_eq] at hno
  let res := (List.finRange 9).foldl (fun acc d => scanStep acc (state.candidates d))
    (zeroBandVec, zeroBandVec, zeroBandVec)
  have hbitZero : (bandVecAnd allCellsMask (bandVecNot res.1) ⟨0, by omega⟩ |||
      bandVecAnd allCellsMask (bandVecNot res.1) ⟨1, by omega⟩ |||
      bandVecAnd allCellsMask (bandVecNot res.1) ⟨2, by omega⟩).toBitVec.getLsbD
      (cellBitPos cell) = false := by
    rw [hno]; simp
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_false_iff] at hbitZero
  have hcbFalse : hasCellBit (bandVecAnd allCellsMask (bandVecNot res.1)) cell = false := by
    unfold hasCellBit cellBand
    have hdiv : cell.val / 27 = 0 ∨ cell.val / 27 = 1 ∨ cell.val / 27 = 2 := by omega
    rcases hdiv with h0 | h1 | h2
    · have : (⟨cell.val / 27, by omega⟩ : Fin 4) = ⟨0, by omega⟩ := by ext; exact h0
      rw [this]; exact hbitZero.1.1
    · have : (⟨cell.val / 27, by omega⟩ : Fin 4) = ⟨1, by omega⟩ := by ext; exact h1
      rw [this]; exact hbitZero.1.2
    · have : (⟨cell.val / 27, by omega⟩ : Fin 4) = ⟨2, by omega⟩ := by ext; exact h2
      rw [this]; exact hbitZero.2
  have hone : hasCellBit res.1 cell = true := by
    unfold hasCellBit bandVecAnd allCellsMask bandVecNot at hcbFalse
    have hlt3 : (cellBand cell).val < 3 := by dsimp [cellBand]; omega
    have hlt27 : cellBitPos cell < 27 := by unfold cellBitPos; omega
    have hlt32 : cellBitPos cell < 32 := by omega
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
      hlt3, ↓reduceIte, allBandCells_getLsbD ⟨cellBitPos cell, hlt27⟩, decide_eq_true hlt32,
      Bool.true_and, Bool.not_eq_false'] at hcbFalse
    exact hcbFalse
  dsimp [res] at hone
  rw [foldl_scanStep_one] at hone
  have hzero : hasCellBit zeroBandVec cell = false := by unfold hasCellBit zeroBandVec; simp
  rw [hzero, Bool.false_or, List.any_eq_true] at hone
  obtain ⟨d, _, hd⟩ := hone
  exact ⟨d, hd⟩

private theorem cellDigit_of_unique_cand (state : State) (cell : Fin 81) (d : Fin 9)
    (hcand : hasCellBit (state.candidates d) cell = true)
    (huniq : ∀ d' : Fin 9, hasCellBit (state.candidates d') cell = true → d' = d) :
    cellDigit state (UInt8.ofNat cell.val) = UInt8.ofNat (d.val + 1) := by
  unfold cellDigit
  have hmaskNe : cellCandidates state (UInt8.ofNat cell.val) ≠ 0 := by
    intro hzero
    have hbit := cellCandidates_hasBit state cell ⟨d.val, by omega⟩
    rw [hzero] at hbit
    have hdLt : d.val < 9 := d.isLt
    simp only [hasBit, UInt16.toBitVec_zero, BitVec.getLsbD_zero, dite_eq_left hdLt] at hbit
    rw [hcand] at hbit; cases hbit
  have hmaskF : (cellCandidates state (UInt8.ofNat cell.val) == 0) = false := by simp [hmaskNe]
  simp only [hmaskF, Bool.false_eq_true, ↓reduceIte]
  have hctz := ctz16_spec (cellCandidates state (UInt8.ofNat cell.val)) hmaskNe
  have hbitCtz := cellCandidates_hasBit state cell
    ⟨(ctz16 (cellCandidates state (UInt8.ofNat cell.val))).toNat, hctz.1⟩
  have htrue : hasBit (cellCandidates state (UInt8.ofNat cell.val))
      (ctz16 (cellCandidates state (UInt8.ofNat cell.val))).toNat = true := hctz.2
  rw [hbitCtz] at htrue
  have hlt9 : (ctz16 (cellCandidates state (UInt8.ofNat cell.val))).toNat < 9 := by
    by_cases h9 : (ctz16 (cellCandidates state (UInt8.ofNat cell.val))).toNat < 9
    · exact h9
    · simp only [dite_eq_right h9] at htrue; cases htrue
  simp only [dite_eq_left hlt9] at htrue
  have hdEq : (⟨(ctz16 (cellCandidates state (UInt8.ofNat cell.val))).toNat, hlt9⟩ : Fin 9) = d :=
    huniq _ htrue
  apply uint8_eq_of_toNat
  have hval := congrArg Fin.val hdEq
  dsimp only at hval
  rw [UInt8.toNat_add, UInt8.toNat_ofNat']
  change ((ctz16 (cellCandidates state (UInt8.ofNat cell.val))).toNat + 1) % 256 = (d.val + 1) % 256
  rw [hval]

private theorem unit_surjective_of_injective (f : Fin 9 → Fin 9)
    (hinj : ∀ i j : Fin 9, f i = f j → i = j) :
    ∀ d : Fin 9, ∃ i : Fin 9, f i = d := by
  intro d
  exact Classical.byContradiction fun hnone => by
    let rest := (List.finRange 9).erase d
    have hrest_len : rest.length = 8 := by
      rw [List.length_erase_of_mem (List.mem_finRange d), List.length_finRange]
    have hnd : ((List.finRange 9).map f).Nodup :=
      List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) (List.nodup_finRange 9)
    have hsub : ∀ x ∈ (List.finRange 9).map f, x ∈ rest := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      have hne : f i ≠ d := fun heq => hnone ⟨i, heq⟩
      exact (List.mem_erase_of_ne hne).mpr (List.mem_finRange (f i))
    have hle := nodup_length_le_of_subset ((List.finRange 9).map f) rest hnd hsub
    simp [hrest_len] at hle

private theorem rowIndex_isPeer (u i j : Fin 9) (hne : i ≠ j) :
    isPeer (rowIndex u i) (rowIndex u j) = true := by
  revert u i j hne; decide

private theorem columnIndex_isPeer (u i j : Fin 9) (hne : i ≠ j) :
    isPeer (columnIndex u i) (columnIndex u j) = true := by
  revert u i j hne; decide

private theorem boxIndex_isPeer (u i j : Fin 9) (hne : i ≠ j) :
    isPeer (boxIndex u i) (boxIndex u j) = true := by
  revert u i j hne; decide

private theorem validUnit_of_peers_ne (sol : Grid) (unitIndex : Fin 9 → Fin 9 → Fin 81)
    (hpeer : ∀ u i j : Fin 9, i ≠ j → isPeer (unitIndex u i) (unitIndex u j) = true)
    (hdigit : ∀ c : Fin 81, ValidDigit (sol c))
    (hne : ∀ a b : Fin 81, isPeer a b = true → sol a ≠ sol b)
    (u : Fin 9) :
    ValidUnit sol unitIndex (UInt8.ofNat u.val) := by
  have hu : (UInt8.ofNat u.val).toNat < 9 := by rw [UInt8.toNat_ofNat']; omega
  have huEq : (⟨(UInt8.ofNat u.val).toNat, hu⟩ : Fin 9) = u := by
    ext; dsimp only; rw [UInt8.toNat_ofNat']; omega
  refine ⟨hu, ?_, ?_⟩
  · intro i; rw [huEq]; exact hdigit (unitIndex u i)
  · intro d; rw [huEq]
    let f : Fin 9 → Fin 9 := fun i => ⟨(sol (unitIndex u i)).toNat - 1, by
      have h1 : 1 ≤ (sol (unitIndex u i)).toNat := (hdigit (unitIndex u i)).1
      have h9 : (sol (unitIndex u i)).toNat ≤ 9 := (hdigit (unitIndex u i)).2
      omega⟩
    have hinj : ∀ i j : Fin 9, f i = f j → i = j := by
      intro i j hfeq
      exact Classical.byContradiction fun hij => by
        have heq : sol (unitIndex u i) = sol (unitIndex u j) := by
          apply uint8_eq_of_toNat
          have h1i : 1 ≤ (sol (unitIndex u i)).toNat := (hdigit (unitIndex u i)).1
          have h1j : 1 ≤ (sol (unitIndex u j)).toNat := (hdigit (unitIndex u j)).1
          have hfv := congrArg Fin.val hfeq
          dsimp [f] at hfv
          omega
        exact hne _ _ (hpeer u i j hij) heq
    obtain ⟨i, hi⟩ := unit_surjective_of_injective f hinj d
    refine ⟨i, uint8_eq_of_toNat ?_⟩
    have h1i : 1 ≤ (sol (unitIndex u i)).toNat := (hdigit (unitIndex u i)).1
    have hfv := congrArg Fin.val hi
    dsimp [f] at hfv
    rw [UInt8.toNat_ofNat']; omega

theorem extractSolution_valid (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state)
    (hall : AllAssigned state) (hno : hasContradiction state = false) :
    ValidSolution puzzle (extractSolution state) := by
  have hcell : ∀ c : Fin 81, ∃ d : Fin 9,
      hasCellBit (state.candidates d) c = true ∧
      extractSolution state c = UInt8.ofNat (d.val + 1) := by
    intro c
    obtain ⟨d, hd⟩ := exists_cand_of_no_contradiction state hno c
    refine ⟨d, hd, ?_⟩
    exact cellDigit_of_unique_cand state c d hd (fun d' hd' => hcons.1 c (hall c) d' d hd' hd)
  have hdigit : ∀ c : Fin 81, ValidDigit (extractSolution state c) := by
    intro c
    obtain ⟨d, _, heq⟩ := hcell c
    rw [heq]
    refine ⟨?_, ?_⟩
    · change 1 ≤ (UInt8.ofNat (d.val + 1)).toNat; rw [UInt8.toNat_ofNat']; omega
    · change (UInt8.ofNat (d.val + 1)).toNat ≤ 9; rw [UInt8.toNat_ofNat']; omega
  have hpeers : ∀ a b : Fin 81, isPeer a b = true →
      extractSolution state a ≠ extractSolution state b := by
    intro a b hpeer heq
    obtain ⟨da, hda, haEq⟩ := hcell a
    obtain ⟨db, hdb, hbEq⟩ := hcell b
    have hnot : hasCellBit (state.candidates da) b = false := hcons.2 a b (hall a) hpeer da hda
    have hdEq : da = db := by
      ext
      have htoNat : (UInt8.ofNat (da.val + 1)).toNat = (UInt8.ofNat (db.val + 1)).toNat := by
        rw [← haEq, ← hbEq, heq]
      rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at htoNat
      omega
    rw [hdEq, hdb] at hnot; cases hnot
  refine ⟨validUnit_of_peers_ne _ rowIndex rowIndex_isPeer hdigit hpeers,
    validUnit_of_peers_ne _ columnIndex columnIndex_isPeer hdigit hpeers,
    validUnit_of_peers_ne _ boxIndex boxIndex_isPeer hdigit hpeers, ?_⟩
  intro c
  by_cases h0 : puzzle c = 0
  · exact Or.inl h0
  · right
    obtain ⟨d, hd, heq⟩ := hcell c
    rw [heq]
    exact hmatch c h0 d hd

theorem extractSolution_eq_of_fits (solution : Grid) (state : State)
    (hcons : StateConsistent state) (hall : AllAssigned state)
    (hfits : SolutionFitsState solution state) :
    extractSolution state = solution := by
  funext cell
  obtain ⟨hdigit, hcand⟩ := hfits cell
  let d : Fin 9 := ⟨(solution cell).toNat - 1, by omega⟩
  have heq := cellDigit_of_unique_cand state cell d hcand
    (fun d' hd' => hcons.1 cell (hall cell) d' d hd' hcand)
  change cellDigit state (UInt8.ofNat cell.val) = solution cell
  rw [heq]
  apply uint8_eq_of_toNat
  rw [UInt8.toNat_ofNat']; dsimp [d]; omega


private theorem stepBoxLine_done_measure_le (state : State)
    (hdone : (stepBoxLine state).1 = .done) :
    progressMeasure (stepBoxLine state).2 ≤ progressMeasure state := by
  unfold stepBoxLine at hdone ⊢
  by_cases hnc : hasContradiction state = true
  · simp [hnc] at hdone
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
    rcases hfold : (List.finRange 9).foldl
        (fun acc d => applyBoxLineDigit acc (UInt8.ofNat (d.val + 1))) (false, state) with ⟨chg, nst⟩
    rw [hfold] at hdone ⊢
    dsimp only at hdone ⊢
    cases chg with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hle := (foldl_applyBoxLineDigit_measure (List.finRange 9) (false, state)).1
      rw [hfold] at hle
      exact hle
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdone
      by_cases hnc2 : hasContradiction nst = true <;> simp [hnc2] at hdone

private theorem stepPropagate_done_measure_le (state : State)
    (hdone : (stepPropagate state).1 = .done) :
    progressMeasure (stepPropagate state).2 ≤ progressMeasure state := by
  unfold stepPropagate at hdone ⊢
  rcases hn : stepNakedSingle state with ⟨ns, nst⟩
  rw [hn] at hdone
  dsimp only at hdone ⊢
  cases ns with
  | progress => simp at hdone
  | contradiction => simp at hdone
  | done =>
    have hnsEq : nst = state := by
      have := stepNakedSingle_done_eq state (by rw [hn])
      rw [hn] at this; exact this
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
    rw [hnsEq] at hdone ⊢
    rcases hh : stepHiddenSingle state with ⟨hs, hst⟩
    rw [hh] at hdone
    dsimp only at hdone ⊢
    cases hs with
    | progress => simp at hdone
    | contradiction => simp at hdone
    | done =>
      have hhsEq : hst = state := by
        have := stepHiddenSingle_done_eq state (by rw [hh])
        rw [hh] at this; exact this
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
      rw [hhsEq] at hdone ⊢
      exact stepBoxLine_done_measure_le state hdone

private theorem propagateFuel_measure_le :
    ∀ (fuel : Nat) (state : State),
      (propagateFuel fuel state).1 = true →
      progressMeasure (propagateFuel fuel state).2 ≤ progressMeasure state
  | 0, _, hok => by simp [propagateFuel] at hok
  | fuel + 1, state, hok => by
    unfold propagateFuel at hok ⊢
    rcases h : stepPropagate state with ⟨st, nextState⟩
    rw [h] at hok
    cases st with
    | progress =>
      have hlt := stepPropagate_measure_lt state (by rw [h])
      rw [h] at hlt; dsimp only at hlt
      exact Nat.le_trans (propagateFuel_measure_le fuel nextState hok) (Nat.le_of_lt hlt)
    | done =>
      have hle := stepPropagate_done_measure_le state (by rw [h])
      rw [h] at hle; exact hle
    | contradiction => simp at hok

private theorem propagate_measure_le (state : State) (hok : (propagate state).1 = true) :
    progressMeasure (propagate state).2 ≤ progressMeasure state :=
  propagateFuel_measure_le (progressMeasure state + 1) state hok

private theorem stepBoxLine_done_no_contradiction (state : State)
    (hdone : (stepBoxLine state).1 = .done) :
    hasContradiction (stepBoxLine state).2 = false := by
  unfold stepBoxLine at hdone ⊢
  by_cases hnc : hasContradiction state = true
  · simp [hnc] at hdone
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
    rcases hfold : (List.finRange 9).foldl
        (fun acc d => applyBoxLineDigit acc (UInt8.ofNat (d.val + 1))) (false, state) with ⟨chg, nst⟩
    rw [hfold] at hdone ⊢
    dsimp only at hdone ⊢
    cases chg with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hsame : ∀ (ds : List (Fin 9)) (acc : Bool × State),
          acc.1 = false →
          (ds.foldl (fun a d => applyBoxLineDigit a (UInt8.ofNat (d.val + 1))) acc).1 = false →
          ∀ (d : Fin 9) (c : Fin 81),
            hasCellBit ((ds.foldl (fun a d => applyBoxLineDigit a (UInt8.ofNat (d.val + 1))) acc).2.candidates d) c =
            hasCellBit (acc.2.candidates d) c := by
        intro ds
        induction ds with
        | nil => intro acc _ _ d c; rfl
        | cons x rest ih =>
          intro acc haccF hresF d c
          rw [List.foldl_cons] at hresF ⊢
          have hmidF : (applyBoxLineDigit acc (UInt8.ofNat (x.val + 1))).1 = false := by
            cases hm : (applyBoxLineDigit acc (UInt8.ofNat (x.val + 1))).1 with
            | false => rfl
            | true =>
              exfalso
              have htrue : ∀ (xs : List (Fin 9)) (a : Bool × State), a.1 = true →
                  (xs.foldl (fun b y => applyBoxLineDigit b (UInt8.ofNat (y.val + 1))) a).1 = true := by
                intro xs
                induction xs with
                | nil => intro a ha; exact ha
                | cons y ys ihy =>
                  intro a ha; rw [List.foldl_cons]; apply ihy
                  unfold applyBoxLineDigit
                  split
                  · dsimp only; simp [ha]
                  · exact ha
              rw [htrue rest _ hm] at hresF; cases hresF
          rw [ih _ hmidF hresF d c]
          unfold applyBoxLineDigit at hmidF ⊢
          have hxDig : 1 ≤ (UInt8.ofNat (x.val + 1)).toNat ∧ (UInt8.ofNat (x.val + 1)).toNat ≤ 9 := by
            rw [UInt8.toNat_ofNat']; omega
          simp only [dite_eq_left hxDig, haccF, Bool.false_or] at hmidF ⊢
          by_cases hdeq : d = ⟨(UInt8.ofNat (x.val + 1)).toNat - 1, by omega⟩
          · simp only [hdeq, ↓reduceIte]
            cases hprev : hasCellBit (acc.2.candidates ⟨(UInt8.ofNat (x.val + 1)).toNat - 1, by omega⟩) c with
            | false =>
              cases hn : hasCellBit (reduceBoxLineForDigit (acc.2.candidates ⟨(UInt8.ofNat (x.val + 1)).toNat - 1, by omega⟩)) c with
              | false => rfl
              | true =>
                have := reduceBoxLineForDigit_subset _ c hn
                rw [hprev] at this; cases this
            | true =>
              cases hn : hasCellBit (reduceBoxLineForDigit (acc.2.candidates ⟨(UInt8.ofNat (x.val + 1)).toNat - 1, by omega⟩)) c with
              | true => rfl
              | false =>
                exfalso
                have hnz : vecNonZero (bandVecAnd (bandVecXor
                    (acc.2.candidates ⟨(UInt8.ofNat (x.val + 1)).toNat - 1, by omega⟩)
                    (reduceBoxLineForDigit (acc.2.candidates ⟨(UInt8.ofNat (x.val + 1)).toNat - 1, by omega⟩)))
                    allCellsMask) = true := by
                  apply vecNonZero_of_hasCellBit _ c
                  unfold hasCellBit bandVecAnd bandVecXor allCellsMask
                  have hlt3 : (cellBand c).val < 3 := by dsimp [cellBand]; omega
                  have hlt27 : cellBitPos c < 27 := by unfold cellBitPos; omega
                  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_xor,
                    BitVec.getLsbD_xor, hlt3, ↓reduceIte, allBandCells_getLsbD ⟨cellBitPos c, hlt27⟩,
                    Bool.and_true]
                  unfold hasCellBit at hprev hn
                  rw [hprev, hn]; rfl
                unfold bandVecXor at hnz
                rw [hnz] at hmidF; cases hmidF
          · simp only [hdeq, ↓reduceIte]
      have hbitEq : ∀ (d : Fin 9) (c : Fin 81),
          hasCellBit (nst.candidates d) c = hasCellBit (state.candidates d) c := by
        intro d c
        have h := hsame (List.finRange 9) (false, state) rfl (by rw [hfold]) d c
        rw [hfold] at h; exact h
      have hstateF : hasContradiction state = false := by
        cases hc : hasContradiction state with
        | false => rfl
        | true => exact absurd hc hnc
      cases hcontra : hasContradiction nst with
      | false => rfl
      | true =>
        exfalso
        unfold hasContradiction candidateCounts at hcontra
        obtain ⟨cell, hcell⟩ := exists_cell_of_vecNonZero_and_allCellsMask _ (by
          rw [show bandVecAnd (bandVecNot ((List.finRange 9).foldl
            (fun acc d => scanStep acc (nst.candidates d)) (zeroBandVec, zeroBandVec, zeroBandVec)).1) allCellsMask =
            bandVecAnd allCellsMask (bandVecNot ((List.finRange 9).foldl
            (fun acc d => scanStep acc (nst.candidates d)) (zeroBandVec, zeroBandVec, zeroBandVec)).1) by
            funext b; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
            intro k _; simp [bandVecAnd, UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_comm]]
          exact hcontra)
        obtain ⟨d, hd⟩ := exists_cand_of_no_contradiction state hstateF cell
        have hnd : hasCellBit (nst.candidates d) cell = true := by rw [hbitEq d cell]; exact hd
        have hone : hasCellBit ((List.finRange 9).foldl
            (fun acc d => scanStep acc (nst.candidates d)) (zeroBandVec, zeroBandVec, zeroBandVec)).1 cell = true := by
          rw [foldl_scanStep_one]
          apply Bool.or_eq_true_iff.mpr; right
          exact List.any_eq_true.mpr ⟨d, List.mem_finRange d, hnd⟩
        unfold hasCellBit bandVecNot at hcell
        have hlt32 : cellBitPos cell < 32 := by unfold cellBitPos; omega
        rw [UInt32.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hlt32, Bool.true_and] at hcell
        unfold hasCellBit at hone; rw [hone] at hcell; cases hcell
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdone
      by_cases hnc2 : hasContradiction nst = true <;> simp [hnc2] at hdone

private theorem stepPropagate_done_no_contradiction (state : State)
    (hdone : (stepPropagate state).1 = .done) :
    hasContradiction (stepPropagate state).2 = false := by
  unfold stepPropagate at hdone ⊢
  rcases hn : stepNakedSingle state with ⟨ns, nst⟩
  rw [hn] at hdone
  dsimp only at hdone ⊢
  cases ns with
  | progress => simp at hdone
  | contradiction => simp at hdone
  | done =>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
    rcases hh : stepHiddenSingle nst with ⟨hs, hst⟩
    rw [hh] at hdone
    dsimp only at hdone ⊢
    cases hs with
    | progress => simp at hdone
    | contradiction => simp at hdone
    | done =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
      exact stepBoxLine_done_no_contradiction hst hdone

private theorem propagateFuel_no_contradiction :
    ∀ (fuel : Nat) (state : State),
      (propagateFuel fuel state).1 = true →
      hasContradiction (propagateFuel fuel state).2 = false
  | 0, _, hok => by simp [propagateFuel] at hok
  | fuel + 1, state, hok => by
    unfold propagateFuel at hok ⊢
    rcases h : stepPropagate state with ⟨st, nextState⟩
    rw [h] at hok
    cases st with
    | progress => exact propagateFuel_no_contradiction fuel nextState hok
    | done =>
      have hnc := stepPropagate_done_no_contradiction state (by rw [h])
      rw [h] at hnc; exact hnc
    | contradiction => simp at hok

theorem propagate_no_contradiction (state : State) (hok : (propagate state).1 = true) :
    hasContradiction (propagate state).2 = false :=
  propagateFuel_no_contradiction (progressMeasure state + 1) state hok

private theorem stepNakedSingle_cand_subset (state : State) (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((stepNakedSingle state).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true := by
  unfold stepNakedSingle at h
  split at h
  · exact h
  · dsimp only at h
    split at h
    · exact h
    · split at h
      · exact h
      · rcases ha : assignCell state _ _ with ⟨ok, nextState⟩
        rw [ha] at h
        have hsub := assignCell_cand_subset state (findFirstCell (scanNakedSingles state))
          (ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state))) + 1) d c
        rw [ha] at hsub
        cases ok <;> exact hsub h

private theorem tryHiddenSingleDigit_cand_subset (acc : StepStatus × State) (digit : UInt8)
    (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((tryHiddenSingleDigit acc digit).2.candidates d) c = true) :
    hasCellBit (acc.2.candidates d) c = true := by
  unfold tryHiddenSingleDigit at h
  split at h
  · exact h
  · split at h
    · rename_i hdigit
      dsimp only at h
      split at h
      · exact h
      · rcases ha : assignCell acc.2 _ digit with ⟨ok, nextState⟩
        rw [ha] at h
        have hsub := assignCell_cand_subset acc.2
          (findFirstCell (scanHiddenSinglesForDigit (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned))
          digit d c
        rw [ha] at hsub
        cases ok <;> exact hsub h
    · exact h

private theorem stepHiddenSingle_cand_subset (state : State) (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((stepHiddenSingle state).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true := by
  unfold stepHiddenSingle at h
  split at h
  · exact h
  · suffices hs : ∀ (ds : List (Fin 9)) (acc : StepStatus × State),
        hasCellBit ((ds.foldl (fun a x => tryHiddenSingleDigit a (UInt8.ofNat (x.val + 1))) acc).2.candidates d) c = true →
        hasCellBit (acc.2.candidates d) c = true by
      exact hs (List.finRange 9) (.done, state) h
    intro ds
    induction ds with
    | nil => intro acc hc; exact hc
    | cons x rest ih =>
      intro acc hc
      rw [List.foldl_cons] at hc
      exact tryHiddenSingleDigit_cand_subset acc (UInt8.ofNat (x.val + 1)) d c (ih _ hc)

theorem applyBoxLineDigit_cand_subset (acc : Bool × State) (digit : UInt8)
    (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((applyBoxLineDigit acc digit).2.candidates d) c = true) :
    hasCellBit (acc.2.candidates d) c = true := by
  unfold applyBoxLineDigit at h
  split at h
  · rename_i hdigit
    dsimp only at h
    by_cases hdeq : d = ⟨digit.toNat - 1, by omega⟩
    · simp only [hdeq, ↓reduceIte] at h
      rw [hdeq]
      exact reduceBoxLineForDigit_subset _ c h
    · simp only [hdeq, ↓reduceIte] at h
      exact h
  · exact h

private theorem stepBoxLine_cand_subset (state : State) (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((stepBoxLine state).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true := by
  unfold stepBoxLine at h
  split at h
  · exact h
  · suffices hs : ∀ (ds : List (Fin 9)) (acc : Bool × State),
        hasCellBit ((ds.foldl (fun a x => applyBoxLineDigit a (UInt8.ofNat (x.val + 1))) acc).2.candidates d) c = true →
        hasCellBit (acc.2.candidates d) c = true by
      rcases hfold : (List.finRange 9).foldl
          (fun acc x => applyBoxLineDigit acc (UInt8.ofNat (x.val + 1))) (false, state) with ⟨chg, nst⟩
      rw [hfold] at h
      dsimp only at h
      have hnst : hasCellBit (nst.candidates d) c = true := by
        cases chg with
        | false => simpa using h
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          split at h <;> exact h
      have hres := hs (List.finRange 9) (false, state)
      rw [hfold] at hres
      exact hres hnst
    intro ds
    induction ds with
    | nil => intro acc hc; exact hc
    | cons x rest ih =>
      intro acc hc
      rw [List.foldl_cons] at hc
      exact applyBoxLineDigit_cand_subset acc (UInt8.ofNat (x.val + 1)) d c (ih _ hc)

private theorem stepPropagate_cand_subset (state : State) (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((stepPropagate state).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true := by
  unfold stepPropagate at h
  rcases hn : stepNakedSingle state with ⟨ns, nst⟩
  rw [hn] at h
  dsimp only at h
  have h1 : hasCellBit (nst.candidates d) c = true → hasCellBit (state.candidates d) c = true := by
    intro hc
    have := stepNakedSingle_cand_subset state d c
    rw [hn] at this; exact this hc
  cases ns with
  | progress => exact h1 h
  | contradiction => exact h1 h
  | done =>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    rcases hh : stepHiddenSingle nst with ⟨hs, hst⟩
    rw [hh] at h
    dsimp only at h
    have h2 : hasCellBit (hst.candidates d) c = true → hasCellBit (nst.candidates d) c = true := by
      intro hc
      have := stepHiddenSingle_cand_subset nst d c
      rw [hh] at this; exact this hc
    cases hs with
    | progress => exact h1 (h2 h)
    | contradiction => exact h1 (h2 h)
    | done =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      exact h1 (h2 (stepBoxLine_cand_subset hst d c h))

private theorem propagateFuel_cand_subset (fuel : Nat) (state : State) (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((propagateFuel fuel state).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true := by
  induction fuel generalizing state with
  | zero => exact h
  | succ fuel ih =>
    unfold propagateFuel at h
    rcases hs : stepPropagate state with ⟨st, nextState⟩
    rw [hs] at h
    have hstep : hasCellBit (nextState.candidates d) c = true → hasCellBit (state.candidates d) c = true := by
      intro hc; have := stepPropagate_cand_subset state d c; rw [hs] at this; exact this hc
    cases st with
    | progress => exact hstep (ih nextState h)
    | done => exact hstep h
    | contradiction => exact hstep h

private theorem propagate_cand_subset (state : State) (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((propagate state).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true :=
  propagateFuel_cand_subset (progressMeasure state + 1) state d c h

theorem solutionFitsState_of_cand_subset (solution : Grid) (prev next : State)
    (hsub : ∀ (d : Fin 9) (c : Fin 81),
      hasCellBit (next.candidates d) c = true → hasCellBit (prev.candidates d) c = true)
    (hfits : SolutionFitsState solution next) :
    SolutionFitsState solution prev := by
  intro cell
  obtain ⟨hd, hc⟩ := hfits cell
  exact ⟨hd, hsub _ cell hc⟩

theorem extractSolution_fits (state : State)
    (hcons : StateConsistent state) (hall : AllAssigned state)
    (hno : hasContradiction state = false) :
    SolutionFitsState (extractSolution state) state := by
  intro cell
  obtain ⟨d, hd⟩ := exists_cand_of_no_contradiction state hno cell
  have heq := cellDigit_of_unique_cand state cell d hd
    (fun d' hd' => hcons.1 cell (hall cell) d' d hd' hd)
  have hval : (extractSolution state cell).toNat = d.val + 1 := by
    change (cellDigit state (UInt8.ofNat cell.val)).toNat = d.val + 1
    rw [heq, UInt8.toNat_ofNat']; omega
  refine ⟨by omega, ?_⟩
  have hdEq : (⟨(extractSolution state cell).toNat - 1, by omega⟩ : Fin 9) = d := by
    ext; dsimp only; omega
  rw [hdEq]; exact hd

def applyNakedPair (state : State) (cell partner : Fin 81) (d0 d1 : Fin 9) : Bool × State :=
  let clear := bandVecOr (peerClearMask cell) (peerClearMask partner)
  let prev0 := state.candidates d0
  let prev1 := state.candidates d1
  let next0 := bandVecAnd prev0 clear
  let next1 := bandVecAnd prev1 clear
  let diff := bandVecAnd (bandVecOr (bandVecXor prev0 next0) (bandVecXor prev1 next1)) allCellsMask
  if !vecNonZero diff then
    (false, state)
  else
    let nextCands : Fin 9 → BandVec := fun d =>
      if d == d1 then next1 else if d == d0 then next0 else state.candidates d
    (true, { candidates := nextCands, assigned := state.assigned })

theorem applyNakedPair_cand_subset (state : State) (cell partner : Fin 81) (d0 d1 : Fin 9)
    (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((applyNakedPair state cell partner d0 d1).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true := by
  unfold applyNakedPair at h
  by_cases hnz : (!vecNonZero (bandVecAnd (bandVecOr
      (bandVecXor (state.candidates d0) (bandVecAnd (state.candidates d0)
        (bandVecOr (peerClearMask cell) (peerClearMask partner))))
      (bandVecXor (state.candidates d1) (bandVecAnd (state.candidates d1)
        (bandVecOr (peerClearMask cell) (peerClearMask partner))))) allCellsMask)) = true
  · simp only [hnz, ↓reduceIte] at h; exact h
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : (d == d1) = true
    · simp only [h1, ↓reduceIte] at h
      have hdeq : d = d1 := by simpa using h1
      subst hdeq
      unfold hasCellBit bandVecAnd at h
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at h
      exact h.1
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h0 : (d == d0) = true
      · simp only [h0, ↓reduceIte] at h
        have hdeq : d = d0 := by simpa using h0
        subst hdeq
        unfold hasCellBit bandVecAnd at h
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at h
        exact h.1
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        exact h

theorem applyNakedPair_consistent (puzzle : Grid) (state : State)
    (cell partner : Fin 81) (d0 d1 : Fin 9)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    StateConsistent (applyNakedPair state cell partner d0 d1).2 ∧
    StateMatchesPuzzle puzzle (applyNakedPair state cell partner d0 d1).2 := by
  have hass : (applyNakedPair state cell partner d0 d1).2.assigned = state.assigned := by
    unfold applyNakedPair
    by_cases hnz : (!vecNonZero (bandVecAnd (bandVecOr
        (bandVecXor (state.candidates d0) (bandVecAnd (state.candidates d0)
          (bandVecOr (peerClearMask cell) (peerClearMask partner))))
        (bandVecXor (state.candidates d1) (bandVecAnd (state.candidates d1)
          (bandVecOr (peerClearMask cell) (peerClearMask partner))))) allCellsMask)) = true
    · simp only [hnz, ↓reduceIte]
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  exact ⟨stateConsistent_of_cand_subset state _ hass
      (applyNakedPair_cand_subset state cell partner d0 d1) hcons,
    stateMatchesPuzzle_of_cand_subset puzzle state _
      (applyNakedPair_cand_subset state cell partner d0 d1) hmatch⟩

theorem applyNakedPair_preserves (puzzle solution : Grid) (state : State)
    (cell partner : Fin 81) (d0 d1 : Fin 9)
    (hpeer : isPeer cell partner = true)
    (hcell : ∀ d : Fin 9, hasCellBit (state.candidates d) cell = true → d = d0 ∨ d = d1)
    (hpartner : ∀ d : Fin 9, hasCellBit (state.candidates d) partner = true → d = d0 ∨ d = d1)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    SolutionFitsState solution (applyNakedPair state cell partner d0 d1).2 := by
  unfold applyNakedPair
  by_cases hnz : (!vecNonZero (bandVecAnd (bandVecOr
      (bandVecXor (state.candidates d0) (bandVecAnd (state.candidates d0)
        (bandVecOr (peerClearMask cell) (peerClearMask partner))))
      (bandVecXor (state.candidates d1) (bandVecAnd (state.candidates d1)
        (bandVecOr (peerClearMask cell) (peerClearMask partner))))) allCellsMask)) = true
  · simp only [hnz, ↓reduceIte]; exact hfits
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    intro other
    obtain ⟨hdig, hbit⟩ := hfits other
    refine ⟨hdig, ?_⟩
    let d : Fin 9 := ⟨(solution other).toNat - 1, by omega⟩
    have hclear : ∀ target : Fin 9, d = target → (target = d0 ∨ target = d1) →
        hasCellBit (bandVecAnd (state.candidates target)
          (bandVecOr (peerClearMask cell) (peerClearMask partner))) other = true := by
      intro target hdt htar
      have hsol_ne : solution cell ≠ solution partner :=
        validSolution_peers_ne puzzle solution hsol cell partner hpeer
      obtain ⟨hcdig, hcbit⟩ := hfits cell
      obtain ⟨hpdig, hpbit⟩ := hfits partner
      let dc : Fin 9 := ⟨(solution cell).toNat - 1, by omega⟩
      let dp : Fin 9 := ⟨(solution partner).toNat - 1, by omega⟩
      have hdc : dc = d0 ∨ dc = d1 := hcell dc hcbit
      have hdp : dp = d0 ∨ dp = d1 := hpartner dp hpbit
      have hdc_ne_dp : dc ≠ dp := by
        intro heq
        apply hsol_ne
        have hv : dc.val = dp.val := congrArg Fin.val heq
        dsimp [dc, dp] at hv
        exact uint8_eq_of_toNat (by omega)
      have hnot_both : ¬ (isPeer cell other = true ∧ isPeer partner other = true) := by
        intro ⟨hpo1, hpo2⟩
        have hne1 : solution cell ≠ solution other :=
          validSolution_peers_ne puzzle solution hsol cell other hpo1
        have hne2 : solution partner ≠ solution other :=
          validSolution_peers_ne puzzle solution hsol partner other hpo2
        have hdc_ne : dc ≠ d := by
          intro heq; apply hne1
          have hv : dc.val = d.val := congrArg Fin.val heq
          dsimp [dc, d] at hv
          exact uint8_eq_of_toNat (by omega)
        have hdp_ne : dp ≠ d := by
          intro heq; apply hne2
          have hv : dp.val = d.val := congrArg Fin.val heq
          dsimp [dp, d] at hv
          exact uint8_eq_of_toNat (by omega)
        rcases hdc with hdc0 | hdc1 <;> rcases hdp with hdp0 | hdp1
        · exact hdc_ne_dp (hdc0.trans hdp0.symm)
        · rcases htar with rfl | rfl
          · exact hdc_ne (hdc0.trans hdt.symm)
          · exact hdp_ne (hdp1.trans hdt.symm)
        · rcases htar with rfl | rfl
          · exact hdp_ne (hdp0.trans hdt.symm)
          · exact hdc_ne (hdc1.trans hdt.symm)
        · exact hdc_ne_dp (hdc1.trans hdp1.symm)
      have hbit_or : hasCellBit (bandVecOr (peerClearMask cell) (peerClearMask partner)) other = true := by
        unfold hasCellBit bandVecOr
        simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true]
        change hasCellBit (peerClearMask cell) other = true ∨ hasCellBit (peerClearMask partner) other = true
        rw [peerClearMask_hasCellBit, peerClearMask_hasCellBit]
        cases h1 : isPeer cell other <;> cases h2 : isPeer partner other
        · left; rfl
        · left; rfl
        · right; rfl
        · exact absurd ⟨h1, h2⟩ hnot_both
      unfold hasCellBit bandVecAnd
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true]
      refine ⟨?_, hbit_or⟩
      rw [← hdt]
      exact hbit
    change hasCellBit
      (if d == d1 then bandVecAnd (state.candidates d1) (bandVecOr (peerClearMask cell) (peerClearMask partner))
       else if d == d0 then bandVecAnd (state.candidates d0) (bandVecOr (peerClearMask cell) (peerClearMask partner))
       else state.candidates d) other = true
    by_cases h1 : (d == d1) = true
    · simp only [h1, ↓reduceIte]
      have hdeq : d = d1 := by simpa using h1
      exact hclear d1 hdeq (Or.inr rfl)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (d == d0) = true
      · simp only [h0, ↓reduceIte]
        have hdeq : d = d0 := by simpa using h0
        exact hclear d0 hdeq (Or.inl rfl)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact hbit

end Qedoku
