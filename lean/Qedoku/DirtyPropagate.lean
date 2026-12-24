import Qedoku.Consistency

namespace Qedoku

structure PropagateState where
  state : State
  hiddenDirty : UInt16
  boxDirty : UInt16

def assignDirty (prop : PropagateState) (cell digit : UInt8) : Bool × PropagateState :=
  let (ok, nextState) := assignCell prop.state cell digit
  if !ok then
    (false, prop)
  else
    let dirty :=
      (List.finRange 9).foldl
        (fun acc d =>
          let dBit : UInt16 := 1 <<< UInt16.ofNat d.val
          if d.val + 1 == digit.toNat ||
              vecNonZero (bandVecAnd (bandVecXor (prop.state.candidates d) (nextState.candidates d)) allCellsMask) then
            acc ||| dBit
          else
            acc)
        0
    (true, { state := nextState, hiddenDirty := prop.hiddenDirty ||| dirty, boxDirty := prop.boxDirty ||| dirty })

def drainNakedSingles (prop : PropagateState) : StepStatus × PropagateState :=
  if hasContradiction prop.state then
    (.contradiction, prop)
  else
    let singles := scanNakedSingles prop.state
    if !vecNonZero singles then
      (.done, prop)
    else
      (List.finRange 81).foldl
        (fun (st, cur) cell =>
          if st == .contradiction then (.contradiction, cur)
          else if !hasCellBit singles cell then (st, cur)
          else if hasCellBit cur.state.assigned cell then (st, cur)
          else
            let mask := cellCandidates cur.state (UInt8.ofNat cell.val)
            if mask == 0 then (.contradiction, cur)
            else
              let digit := ctz16 mask + 1
              let (ok, nextProp) := assignDirty cur (UInt8.ofNat cell.val) digit
              if ok then (.progress, nextProp) else (.contradiction, nextProp))
        (.done, prop)

def drainHiddenDigit (acc : StepStatus × PropagateState) (d : Fin 9) : StepStatus × PropagateState :=
  let (st, prop) := acc
  if st != .done then (st, prop)
  else
    let dBit : UInt16 := 1 <<< UInt16.ofNat d.val
    if (prop.hiddenDirty &&& dBit) == 0 then (st, prop)
    else
      let propCleared := { prop with hiddenDirty := prop.hiddenDirty &&& (~~~dBit) }
      if hasDigitHouseContradiction (prop.state.candidates d) then (.contradiction, propCleared)
      else
        let singles := scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned
        if !vecNonZero singles then (st, propCleared)
        else
          (List.finRange 81).foldl
            (fun (curSt, cur) cell =>
              if curSt == .contradiction then (.contradiction, cur)
              else if !hasCellBit singles cell then (curSt, cur)
              else if !hasCellBit (cur.state.candidates d) cell then (.contradiction, cur)
              else if hasCellBit cur.state.assigned cell then (curSt, cur)
              else
                let (ok, nextProp) := assignDirty cur (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))
                if ok then (.progress, nextProp) else (.contradiction, nextProp))
            (st, propCleared)

def drainHiddenSingles (prop : PropagateState) : StepStatus × PropagateState :=
  if prop.hiddenDirty == 0 then (.done, prop)
  else (List.finRange 9).foldl drainHiddenDigit (.done, prop)

def drainBoxLineDigit (acc : Bool × PropagateState) (d : Fin 9) : Bool × PropagateState :=
  let (changed, prop) := acc
  let dBit : UInt16 := 1 <<< UInt16.ofNat d.val
  if (prop.boxDirty &&& dBit) == 0 then (changed, prop)
  else
    let (stepChanged, nextState) := applyBoxLineDigit (false, prop.state) (UInt8.ofNat (d.val + 1))
    let nextBox := prop.boxDirty &&& (~~~dBit)
    if stepChanged then
      (true, { state := nextState, hiddenDirty := prop.hiddenDirty ||| dBit, boxDirty := nextBox })
    else
      (changed, { prop with boxDirty := nextBox })

def drainBoxLine (prop : PropagateState) : Bool × PropagateState :=
  if prop.boxDirty == 0 then (false, prop)
  else (List.finRange 9).foldl drainBoxLineDigit (false, prop)

def rootBoxLineMaxAssigned : Nat := 29

def rootBoxLineMinUnassigned (state : State) : UInt8 :=
  if 81 - unassignedCount state > rootBoxLineMaxAssigned then 81 else 0

def branchBoxLineMinUnassigned : UInt8 := 32

def allAssignedVec (a : BandVec) : Bool :=
  ((a ⟨0, by omega⟩ &&& a ⟨1, by omega⟩ &&& a ⟨2, by omega⟩ &&& allBandCells) == allBandCells)

def stepPropagateDirty (minBoxUnassigned : UInt8) (prop : PropagateState) : StepStatus × PropagateState :=
  let (nakedSt, nakedProp) := drainNakedSingles prop
  if nakedSt != .done then
    (nakedSt, nakedProp)
  else if allAssignedVec nakedProp.state.assigned then
    (.done, nakedProp)
  else
    let (hiddenSt, hiddenProp) := drainHiddenSingles nakedProp
    if hiddenSt != .done then
      (hiddenSt, hiddenProp)
    else if minBoxUnassigned > 0 && unassignedCount hiddenProp.state < minBoxUnassigned.toNat then
      (.done, hiddenProp)
    else
      let (changed, boxProp) := drainBoxLine hiddenProp
      if changed then (.progress, boxProp) else (.done, boxProp)

def propagateDirtyFuel (minBoxUnassigned : UInt8) : Nat → PropagateState → Bool × State
  | 0, prop => (false, prop.state)
  | fuel + 1, prop =>
    match stepPropagateDirty minBoxUnassigned prop with
    | (.progress, nextProp) => propagateDirtyFuel minBoxUnassigned fuel nextProp
    | (.done, nextProp) => (true, nextProp.state)
    | (.contradiction, nextProp) => (false, nextProp.state)

def propagateWithDirty (state : State) (initialDirty : UInt16) (minBoxUnassigned : UInt8 := 0) : Bool × State :=
  propagateDirtyFuel minBoxUnassigned (progressMeasure state + 1)
    { state := state, hiddenDirty := initialDirty, boxDirty := initialDirty }

private theorem assignCell_eq_of_false (state : State) (cell digit : UInt8)
    (hf : (assignCell state cell digit).1 = false) :
    (assignCell state cell digit).2 = state := by
  unfold assignCell at hf ⊢
  by_cases hc : cell.toNat < 81
  · simp only [dite_eq_left hc] at hf ⊢
    by_cases hd : 1 ≤ digit.toNat ∧ digit.toNat ≤ 9
    · simp only [dite_eq_left hd] at hf ⊢
      by_cases hnz : vecNonZero (bandVecAnd (state.candidates ⟨digit.toNat - 1, by omega⟩) (cellMask ⟨cell.toNat, hc⟩)) = true
      · simp [hnz] at hf
      · simp [hnz]
    · simp [hd]
  · simp [hc]

private theorem assignDirty_eq_assignCell (prop : PropagateState) (cell digit : UInt8) :
    (assignDirty prop cell digit).1 = (assignCell prop.state cell digit).1 ∧
    (assignDirty prop cell digit).2.state = (assignCell prop.state cell digit).2 := by
  unfold assignDirty
  rcases ha : assignCell prop.state cell digit with ⟨ok, nextState⟩
  cases ok with
  | false =>
    have hst := assignCell_eq_of_false prop.state cell digit (by rw [ha])
    rw [ha] at hst
    dsimp only at hst
    simp [hst.symm]
  | true => simp

private theorem drainNakedSingles_props (prop : PropagateState) :
    let res := drainNakedSingles prop
    (∀ d c, hasCellBit (res.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) ∧
    (progressMeasure res.2.state ≤ progressMeasure prop.state) ∧
    (res.1 = .progress → progressMeasure res.2.state < progressMeasure prop.state) ∧
    (res.1 = .done → hasContradiction res.2.state = false) ∧
    (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
      StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
    (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
      res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2.state) := by
  unfold drainNakedSingles
  by_cases hc : hasContradiction prop.state = true
  · simp only [hc, ↓reduceIte]
    refine ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h), (fun h => by cases h),
      fun _ h1 h2 => ⟨h1, h2⟩, fun puzzle solution _ hfits => ?_⟩
    have hf := hasContradiction_false_of_fits solution prop.state hfits
    rw [hc] at hf; cases hf
  · have hcf : hasContradiction prop.state = false := by cases h : hasContradiction prop.state <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    by_cases hnz : vecNonZero (scanNakedSingles prop.state) = true
    · simp only [hnz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      generalize List.finRange 81 = cells
      let singles := scanNakedSingles prop.state
      let step : StepStatus × PropagateState → Fin 81 → StepStatus × PropagateState :=
        fun (st, cur) cell =>
          if st == .contradiction then (.contradiction, cur)
          else if !hasCellBit singles cell then (st, cur)
          else if hasCellBit cur.state.assigned cell then (st, cur)
          else
            let mask := cellCandidates cur.state (UInt8.ofNat cell.val)
            if mask == 0 then (.contradiction, cur)
            else
              let digit := ctz16 mask + 1
              let (ok, nextProp) := assignDirty cur (UInt8.ofNat cell.val) digit
              if ok then (.progress, nextProp) else (.contradiction, nextProp)
      have hfold : ∀ (cs : List (Fin 81)) (acc : StepStatus × PropagateState),
          (∀ d c, hasCellBit (acc.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) →
          (progressMeasure acc.2.state ≤ progressMeasure prop.state) →
          (acc.1 = .progress → progressMeasure acc.2.state < progressMeasure prop.state) →
          (acc.1 = .done → hasContradiction acc.2.state = false) →
          (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
            StateConsistent acc.2.state ∧ StateMatchesPuzzle puzzle acc.2.state) →
          (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
            acc.1 ≠ .contradiction ∧ SolutionFitsState solution acc.2.state) →
          let res := cs.foldl step acc
          (∀ d c, hasCellBit (res.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) ∧
          (progressMeasure res.2.state ≤ progressMeasure prop.state) ∧
          (res.1 = .progress → progressMeasure res.2.state < progressMeasure prop.state) ∧
          (res.1 = .done → hasContradiction res.2.state = false) ∧
          (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
            StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
          (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
            res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2.state) := by
        intro cs
        induction cs with
        | nil =>
          intro acc hsub hle hlt hno hcons hfits
          exact ⟨hsub, hle, hlt, hno, hcons, hfits⟩
        | cons cell rest ih =>
          intro acc hsub hle hlt hno hcons hfits
          dsimp only [List.foldl]
          rcases acc with ⟨st, cur⟩
          dsimp only [step]
          by_cases hct : (st == .contradiction) = true
          · simp only [hct, ↓reduceIte]
            have hstC : st = .contradiction := by simpa using hct
            exact ih (.contradiction, cur) hsub hle (fun h => by cases h) (fun h => by cases h) hcons
              (fun p s hs hf => by have := (hfits p s hs hf).1; exact absurd hstC this)
          · simp only [hct, Bool.false_eq_true, ↓reduceIte]
            by_cases hs : hasCellBit singles cell = true
            · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases ha : hasCellBit cur.state.assigned cell = true
              · simp only [ha, ↓reduceIte]
                exact ih (st, cur) hsub hle hlt hno hcons hfits
              · have haf : hasCellBit cur.state.assigned cell = false := by
                  cases h : hasCellBit cur.state.assigned cell <;> simp_all
                simp only [haf, Bool.false_eq_true, ↓reduceIte]
                by_cases hm0 : (cellCandidates cur.state (UInt8.ofNat cell.val) == 0) = true
                · simp only [hm0, ↓reduceIte]
                  refine ih (.contradiction, cur) hsub hle (fun h => by cases h) (fun h => by cases h) hcons ?_
                  intro puzzle solution hsol hfit0
                  exfalso
                  have hcurFit := (hfits puzzle solution hsol hfit0).2
                  obtain ⟨hdig, hcand⟩ := hcurFit cell
                  have hbit := cellCandidates_hasBit cur.state cell ⟨(solution cell).toNat - 1, by omega⟩
                  have hm0' : cellCandidates cur.state (UInt8.ofNat cell.val) = 0 := by simpa using hm0
                  rw [hm0'] at hbit
                  simp only [hasBit, UInt16.toBitVec_zero, BitVec.getLsbD_zero,
                    dite_eq_left (show (solution cell).toNat - 1 < 9 by omega)] at hbit
                  rw [hcand] at hbit; cases hbit
                · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
                  let dig := ctz16 (cellCandidates cur.state (UInt8.ofNat cell.val)) + 1
                  have had := assignDirty_eq_assignCell cur (UInt8.ofNat cell.val) dig
                  rcases hd : assignDirty cur (UInt8.ofNat cell.val) dig with ⟨ok, nextProp⟩
                  rw [hd] at had
                  dsimp only at had
                  have hsub' : ∀ d c, hasCellBit (nextProp.state.candidates d) c = true →
                      hasCellBit (prop.state.candidates d) c = true := by
                    intro d c hc'
                    rw [had.2] at hc'
                    exact hsub d c (assignCell_cand_subset cur.state (UInt8.ofNat cell.val) dig d c hc')
                  have hcons' : ∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
                      StateConsistent nextProp.state ∧ StateMatchesPuzzle puzzle nextProp.state := by
                    intro puzzle h1 h2
                    have hc0 := hcons puzzle h1 h2
                    rw [had.2]
                    exact ⟨assignCell_consistent cur.state _ _ hc0.1,
                      assignCell_matchesPuzzle puzzle cur.state _ _ hc0.2⟩
                  have hdigEqOfFits : ∀ solution, SolutionFitsState solution prop.state →
                      SolutionFitsState solution cur.state → dig = solution cell := by
                    intro solution hfit0 hcurFit
                    have hmne : cellCandidates cur.state (UInt8.ofNat cell.val) ≠ 0 := by
                      intro hz; apply hm0; simp [hz]
                    have hctz := ctz16_spec (cellCandidates cur.state (UInt8.ofNat cell.val)) hmne
                    have hlt16 : (ctz16 (cellCandidates cur.state (UInt8.ofNat cell.val))).toNat < 16 := hctz.1
                    have hbit := cellCandidates_hasBit cur.state cell
                      ⟨(ctz16 (cellCandidates cur.state (UInt8.ofNat cell.val))).toNat, hlt16⟩
                    dsimp only at hbit
                    rw [hctz.2] at hbit
                    by_cases h9 : (ctz16 (cellCandidates cur.state (UInt8.ofNat cell.val))).toNat < 9
                    · simp only [dite_eq_left h9] at hbit
                      have hcand0 := hsub _ cell hbit.symm
                      have hdeq := scanNakedSingles_unique solution prop.state cell
                        ⟨(ctz16 (cellCandidates cur.state (UInt8.ofNat cell.val))).toNat, h9⟩ hfit0 hs hcand0
                      apply uint8_eq_of_toNat
                      dsimp only [dig]
                      rw [← hdeq, UInt8.toNat_add, UInt8.toNat_ofNat']
                      have h1 : (1 : UInt8).toNat = 1 := rfl
                      dsimp only
                      omega
                    · simp only [dite_eq_right h9] at hbit; cases hbit
                  cases ok with
                  | true =>
                    simp only [↓reduceIte]
                    have hmlt : progressMeasure nextProp.state < progressMeasure prop.state := by
                      rw [had.2]
                      have h1 := assignCell_measure_lt cur.state cell dig haf had.1.symm
                      exact Nat.lt_of_lt_of_le h1 hle
                    refine ih (.progress, nextProp) hsub' (Nat.le_of_lt hmlt) (fun _ => hmlt)
                      (fun h => by cases h) hcons' ?_
                    intro puzzle solution hsol hfit0
                    have hcurFit := (hfits puzzle solution hsol hfit0).2
                    have hdigEq := hdigEqOfFits solution hfit0 hcurFit
                    have hap := assignCell_preserves puzzle solution cur.state cell hsol hcurFit
                    dsimp only at hap
                    rw [← hdigEq, ← had.2] at hap
                    exact ⟨(fun h => by cases h), hap.2⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hmle : progressMeasure nextProp.state ≤ progressMeasure prop.state := by
                      rw [had.2, assignCell_eq_of_false cur.state _ _ had.1.symm]
                      exact hle
                    refine ih (.contradiction, nextProp) hsub' hmle (fun h => by cases h)
                      (fun h => by cases h) hcons' ?_
                    intro puzzle solution hsol hfit0
                    exfalso
                    have hcurFit := (hfits puzzle solution hsol hfit0).2
                    have hdigEq := hdigEqOfFits solution hfit0 hcurFit
                    have hap := assignCell_preserves puzzle solution cur.state cell hsol hcurFit
                    dsimp only at hap
                    rw [← hdigEq, ← had.1] at hap
                    cases hap.1
            · have hsf : hasCellBit singles cell = false := Bool.eq_false_iff.mpr hs
              simp only [hsf, Bool.not_false, ↓reduceIte]
              exact ih (st, cur) hsub hle hlt hno hcons hfits
      exact hfold cells (.done, prop) (fun _ _ h => h) (Nat.le_refl _)
        (fun h => by cases h) (fun _ => hcf) (fun _ h1 h2 => ⟨h1, h2⟩)
        (fun _ _ _ hf => ⟨(fun h => by cases h), hf⟩)
    · have hnzf : vecNonZero (scanNakedSingles prop.state) = false := by
        cases h' : vecNonZero (scanNakedSingles prop.state)
        · rfl
        · exact absurd h' hnz
      simp only [hnzf, Bool.not_false, ↓reduceIte]
      exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h), fun _ => hcf,
        fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hf => ⟨(fun h => by cases h), hf⟩⟩

private theorem drainHiddenDigit_props (acc : StepStatus × PropagateState) (d : Fin 9) :
    let res := drainHiddenDigit acc d
    (∀ d' c, hasCellBit (res.2.state.candidates d') c = true → hasCellBit (acc.2.state.candidates d') c = true) ∧
    (progressMeasure res.2.state ≤ progressMeasure acc.2.state) ∧
    ((acc.1 = .done ∧ res.1 = .progress) → progressMeasure res.2.state < progressMeasure acc.2.state) ∧
    (∀ puzzle, StateConsistent acc.2.state → StateMatchesPuzzle puzzle acc.2.state →
      StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
    (∀ puzzle solution, ValidSolution puzzle solution → acc.1 ≠ .contradiction →
      SolutionFitsState solution acc.2.state →
      res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2.state) := by
  rcases acc with ⟨st, prop⟩
  unfold drainHiddenDigit
  by_cases hnd : (st != .done) = true
  · simp only [hnd, ↓reduceIte]
    have hstNe : st ≠ .done := by simpa using hnd
    exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => absurd h.1 hstNe),
      fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hne hf => ⟨hne, hf⟩⟩
  · simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    by_cases hbit : ((prop.hiddenDirty &&& (1 <<< UInt16.ofNat d.val)) == 0) = true
    · simp only [hbit, ↓reduceIte]
      exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h.1; cases h.2),
        fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hne hf => ⟨hne, hf⟩⟩
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      by_cases hhc : hasDigitHouseContradiction (prop.state.candidates d) = true
      · simp only [hhc, ↓reduceIte]
        refine ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h.2),
          fun _ h1 h2 => ⟨h1, h2⟩, fun puzzle solution hsol _ hf => ?_⟩
        have hfalse := hasDigitHouseContradiction_false_of_fits puzzle solution prop.state d hsol hf
        rw [hfalse] at hhc; cases hhc
      · simp only [hhc, Bool.false_eq_true, ↓reduceIte]
        let hs := scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned
        by_cases hnz : vecNonZero hs = true
        · have hnz' : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) = true := hnz
          simp only [hnz', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          generalize List.finRange 81 = cells
          let propCleared : PropagateState := { prop with hiddenDirty := prop.hiddenDirty &&& (~~~(1 <<< UInt16.ofNat d.val)) }
          let step : StepStatus × PropagateState → Fin 81 → StepStatus × PropagateState :=
            fun (curSt, cur) cell =>
              if curSt == .contradiction then (.contradiction, cur)
              else if !hasCellBit hs cell then (curSt, cur)
              else if !hasCellBit (cur.state.candidates d) cell then (.contradiction, cur)
              else if hasCellBit cur.state.assigned cell then (curSt, cur)
              else
                let (ok, nextProp) := assignDirty cur (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))
                if ok then (.progress, nextProp) else (.contradiction, nextProp)
          have hfold : ∀ (cs : List (Fin 81)) (curAcc : StepStatus × PropagateState),
              (∀ d' c, hasCellBit (curAcc.2.state.candidates d') c = true → hasCellBit (prop.state.candidates d') c = true) →
              (progressMeasure curAcc.2.state ≤ progressMeasure prop.state) →
              ((st = .done ∧ curAcc.1 = .progress) → progressMeasure curAcc.2.state < progressMeasure prop.state) →
              (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
                StateConsistent curAcc.2.state ∧ StateMatchesPuzzle puzzle curAcc.2.state) →
              (∀ puzzle solution, ValidSolution puzzle solution → st ≠ .contradiction →
                SolutionFitsState solution prop.state →
                curAcc.1 ≠ .contradiction ∧ SolutionFitsState solution curAcc.2.state) →
              let res := cs.foldl step curAcc
              (∀ d' c, hasCellBit (res.2.state.candidates d') c = true → hasCellBit (prop.state.candidates d') c = true) ∧
              (progressMeasure res.2.state ≤ progressMeasure prop.state) ∧
              ((st = .done ∧ res.1 = .progress) → progressMeasure res.2.state < progressMeasure prop.state) ∧
              (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
                StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
              (∀ puzzle solution, ValidSolution puzzle solution → st ≠ .contradiction →
                SolutionFitsState solution prop.state →
                res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2.state) := by
            intro cs
            induction cs with
            | nil =>
              intro curAcc h1 h2 h3 h4 h5
              exact ⟨h1, h2, h3, h4, h5⟩
            | cons cell rest ih =>
              intro curAcc hsub hle hlt hcons hfits
              dsimp only [List.foldl]
              rcases curAcc with ⟨curSt, cur⟩
              dsimp only [step]
              by_cases hcc : (curSt == .contradiction) = true
              · simp only [hcc, ↓reduceIte]
                have hcurC : curSt = .contradiction := by simpa using hcc
                exact ih (.contradiction, cur) hsub hle (fun h => by cases h.2) hcons
                  (fun p s hs hne hf => absurd hcurC (hfits p s hs hne hf).1)
              · simp only [hcc, Bool.false_eq_true, ↓reduceIte]
                by_cases hhs : hasCellBit hs cell = true
                · simp only [hhs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  by_cases hcd : hasCellBit (cur.state.candidates d) cell = true
                  · simp only [hcd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    by_cases ha : hasCellBit cur.state.assigned cell = true
                    · simp only [ha, ↓reduceIte]
                      exact ih (curSt, cur) hsub hle hlt hcons hfits
                    · have haf : hasCellBit cur.state.assigned cell = false := by
                        cases h : hasCellBit cur.state.assigned cell <;> simp_all
                      simp only [haf, Bool.false_eq_true, ↓reduceIte]
                      have had := assignDirty_eq_assignCell cur (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))
                      rcases hd : assignDirty cur (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1)) with ⟨ok, nextProp⟩
                      rw [hd] at had
                      dsimp only at had
                      have hsub' : ∀ d' c, hasCellBit (nextProp.state.candidates d') c = true →
                          hasCellBit (prop.state.candidates d') c = true := by
                        intro d' c hc'
                        rw [had.2] at hc'
                        exact hsub d' c (assignCell_cand_subset cur.state _ _ d' c hc')
                      have hcons' : ∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
                          StateConsistent nextProp.state ∧ StateMatchesPuzzle puzzle nextProp.state := by
                        intro puzzle h1 h2
                        have hc0 := hcons puzzle h1 h2
                        rw [had.2]
                        exact ⟨assignCell_consistent cur.state _ _ hc0.1,
                          assignCell_matchesPuzzle puzzle cur.state _ _ hc0.2⟩
                      cases ok with
                      | true =>
                        simp only [↓reduceIte]
                        have hmlt : progressMeasure nextProp.state < progressMeasure prop.state := by
                          rw [had.2]
                          have h1 := assignCell_measure_lt cur.state cell (UInt8.ofNat (d.val + 1)) haf had.1.symm
                          exact Nat.lt_of_lt_of_le h1 hle
                        refine ih (.progress, nextProp) hsub' (Nat.le_of_lt hmlt) (fun _ => hmlt) hcons' ?_
                        intro puzzle solution hsol hne hfit0
                        have hcurFit := (hfits puzzle solution hsol hne hfit0).2
                        have hsolEq := scanHiddenSinglesForDigit_unique puzzle solution prop.state d cell hsol hfit0 hhs
                        have hap := assignCell_preserves puzzle solution cur.state cell hsol hcurFit
                        dsimp only at hap
                        rw [hsolEq, ← had.2] at hap
                        exact ⟨(fun h => by cases h), hap.2⟩
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        have hmle : progressMeasure nextProp.state ≤ progressMeasure prop.state := by
                          rw [had.2, assignCell_eq_of_false cur.state _ _ had.1.symm]
                          exact hle
                        refine ih (.contradiction, nextProp) hsub' hmle (fun h => by cases h.2) hcons' ?_
                        intro puzzle solution hsol hne hfit0
                        exfalso
                        have hcurFit := (hfits puzzle solution hsol hne hfit0).2
                        have hsolEq := scanHiddenSinglesForDigit_unique puzzle solution prop.state d cell hsol hfit0 hhs
                        have hap := assignCell_preserves puzzle solution cur.state cell hsol hcurFit
                        dsimp only at hap
                        rw [hsolEq, ← had.1] at hap
                        cases hap.1
                  · have hcdf : hasCellBit (cur.state.candidates d) cell = false := Bool.eq_false_iff.mpr hcd
                    simp only [hcdf, Bool.not_false, ↓reduceIte]
                    refine ih (.contradiction, cur) hsub hle (fun h => by cases h.2) hcons ?_
                    intro puzzle solution hsol hne hfit0
                    exfalso
                    have hcurFit := (hfits puzzle solution hsol hne hfit0).2
                    have hsolEq := scanHiddenSinglesForDigit_unique puzzle solution prop.state d cell hsol hfit0 hhs
                    obtain ⟨hdig, hcand⟩ := hcurFit cell
                    have hnat : (solution cell).toNat - 1 = d.val := by
                      rw [hsolEq, UInt8.toNat_ofNat']; omega
                    have hdEq : (⟨(solution cell).toNat - 1, by omega⟩ : Fin 9) = d := Fin.ext hnat
                    rw [hdEq] at hcand
                    rw [hcdf] at hcand; cases hcand
                · have hhsf : hasCellBit hs cell = false := Bool.eq_false_iff.mpr hhs
                  simp only [hhsf, Bool.not_false, ↓reduceIte]
                  exact ih (curSt, cur) hsub hle hlt hcons hfits
          exact hfold cells (st, propCleared) (fun _ _ h => h) (Nat.le_refl _)
            (fun h => by cases h.1; cases h.2) (fun _ h1 h2 => ⟨h1, h2⟩)
            (fun _ _ _ hne hf => ⟨hne, hf⟩)
        · have hnzf : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) = false := by
            cases h' : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned)
            · rfl
            · exact absurd h' hnz
          simp only [hnzf, Bool.not_false, ↓reduceIte]
          exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h.1; cases h.2),
            fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hne hf => ⟨hne, hf⟩⟩

private theorem drainHiddenSingles_props (prop : PropagateState) :
    let res := drainHiddenSingles prop
    (∀ d c, hasCellBit (res.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) ∧
    (progressMeasure res.2.state ≤ progressMeasure prop.state) ∧
    (res.1 = .progress → progressMeasure res.2.state < progressMeasure prop.state) ∧
    (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
      StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
    (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
      res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2.state) := by
  unfold drainHiddenSingles
  by_cases h0 : (prop.hiddenDirty == 0) = true
  · simp only [h0, ↓reduceIte]
    exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h),
      fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hf => ⟨by decide, hf⟩⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hfold : ∀ (ds : List (Fin 9)) (acc : StepStatus × PropagateState),
        (∀ d c, hasCellBit (acc.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) →
        (progressMeasure acc.2.state ≤ progressMeasure prop.state) →
        (acc.1 = .progress → progressMeasure acc.2.state < progressMeasure prop.state) →
        (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
          StateConsistent acc.2.state ∧ StateMatchesPuzzle puzzle acc.2.state) →
        (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
          acc.1 ≠ .contradiction ∧ SolutionFitsState solution acc.2.state) →
        let res := ds.foldl drainHiddenDigit acc
        (∀ d c, hasCellBit (res.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) ∧
        (progressMeasure res.2.state ≤ progressMeasure prop.state) ∧
        (res.1 = .progress → progressMeasure res.2.state < progressMeasure prop.state) ∧
        (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
          StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
        (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
          res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2.state) := by
      intro ds
      induction ds with
      | nil =>
        intro acc h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      | cons d rest ih =>
        intro acc hsub hle hlt hcons hfits
        dsimp only [List.foldl]
        have hd := drainHiddenDigit_props acc d
        refine ih (drainHiddenDigit acc d)
          (fun d' c hc => hsub d' c (hd.1 d' c hc))
          (Nat.le_trans hd.2.1 hle)
          (fun hp => by
            cases ha : acc.1 with
            | progress => exact Nat.lt_of_le_of_lt hd.2.1 (hlt ha)
            | done => exact Nat.lt_of_lt_of_le (hd.2.2.1 ⟨ha, hp⟩) hle
            | contradiction =>
              unfold drainHiddenDigit at hp
              simp [ha] at hp)
          (fun puzzle h1 h2 => hd.2.2.2.1 puzzle (hcons puzzle h1 h2).1 (hcons puzzle h1 h2).2)
          (fun puzzle solution hsol hf =>
            have h0 := hfits puzzle solution hsol hf
            hd.2.2.2.2 puzzle solution hsol h0.1 h0.2)
    exact hfold (List.finRange 9) (.done, prop) (fun _ _ h => h) (Nat.le_refl _)
      (fun h => by cases h) (fun _ h1 h2 => ⟨h1, h2⟩) (fun _ _ _ hf => ⟨(fun h => by cases h), hf⟩)

private theorem drainBoxLineDigit_props (acc : Bool × PropagateState) (d : Fin 9) :
    let res := drainBoxLineDigit acc d
    (∀ d' c, hasCellBit (res.2.state.candidates d') c = true → hasCellBit (acc.2.state.candidates d') c = true) ∧
    (progressMeasure res.2.state ≤ progressMeasure acc.2.state) ∧
    ((acc.1 = false ∧ res.1 = true) → progressMeasure res.2.state < progressMeasure acc.2.state) ∧
    (∀ puzzle, StateConsistent acc.2.state → StateMatchesPuzzle puzzle acc.2.state →
      StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
    (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution acc.2.state →
      SolutionFitsState solution res.2.state) := by
  rcases acc with ⟨ch, prop⟩
  unfold drainBoxLineDigit
  by_cases hbit : ((prop.boxDirty &&& (1 <<< UInt16.ofNat d.val)) == 0) = true
  · simp only [hbit, ↓reduceIte]
    exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h.1; cases h.2),
      fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hf => hf⟩
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    have hm := applyBoxLineDigit_measure (false, prop.state) (UInt8.ofNat (d.val + 1))
    have hc := applyBoxLineDigit_consistent
    have hp := applyBoxLineDigit_preserves
    rcases ha : applyBoxLineDigit (false, prop.state) (UInt8.ofNat (d.val + 1)) with ⟨stepCh, nextState⟩
    rw [ha] at hm
    dsimp only at hm
    cases stepCh with
    | true =>
      simp only [↓reduceIte]
      have hsub : ∀ d' c, hasCellBit (nextState.candidates d') c = true →
          hasCellBit (prop.state.candidates d') c = true := by
        intro d' c hc'
        have hbox := applyBoxLineDigit_cand_subset (false, prop.state) (UInt8.ofNat (d.val + 1)) d' c
        rw [ha] at hbox
        exact hbox hc'
      refine ⟨hsub, hm.1, (fun _ => hm.2 rfl rfl), ?_, ?_⟩
      · intro puzzle h1 h2
        have h := hc puzzle (false, prop.state) (UInt8.ofNat (d.val + 1)) h1 h2
        rw [ha] at h; exact h
      · intro puzzle solution hsol hf
        have h := hp puzzle solution (false, prop.state) d hsol hf
        rw [ha] at h; exact h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h.1; cases h.2),
        fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hf => hf⟩

private theorem drainBoxLine_props (prop : PropagateState) :
    let res := drainBoxLine prop
    (∀ d c, hasCellBit (res.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) ∧
    (progressMeasure res.2.state ≤ progressMeasure prop.state) ∧
    (res.1 = true → progressMeasure res.2.state < progressMeasure prop.state) ∧
    (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
      StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
    (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
      SolutionFitsState solution res.2.state) := by
  unfold drainBoxLine
  by_cases h0 : (prop.boxDirty == 0) = true
  · simp only [h0, ↓reduceIte]
    exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h),
      fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hf => hf⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hfold : ∀ (ds : List (Fin 9)) (acc : Bool × PropagateState),
        (∀ d c, hasCellBit (acc.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) →
        (progressMeasure acc.2.state ≤ progressMeasure prop.state) →
        (acc.1 = true → progressMeasure acc.2.state < progressMeasure prop.state) →
        (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
          StateConsistent acc.2.state ∧ StateMatchesPuzzle puzzle acc.2.state) →
        (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
          SolutionFitsState solution acc.2.state) →
        let res := ds.foldl drainBoxLineDigit acc
        (∀ d c, hasCellBit (res.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) ∧
        (progressMeasure res.2.state ≤ progressMeasure prop.state) ∧
        (res.1 = true → progressMeasure res.2.state < progressMeasure prop.state) ∧
        (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
          StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
        (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
          SolutionFitsState solution res.2.state) := by
      intro ds
      induction ds with
      | nil =>
        intro acc h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      | cons d rest ih =>
        intro acc hsub hle hlt hcons hfits
        dsimp only [List.foldl]
        have hd := drainBoxLineDigit_props acc d
        refine ih (drainBoxLineDigit acc d)
          (fun d' c hc => hsub d' c (hd.1 d' c hc))
          (Nat.le_trans hd.2.1 hle)
          (fun hp => by
            cases ha : acc.1 with
            | true => exact Nat.lt_of_le_of_lt hd.2.1 (hlt ha)
            | false => exact Nat.lt_of_lt_of_le (hd.2.2.1 ⟨ha, hp⟩) hle)
          (fun puzzle h1 h2 => hd.2.2.2.1 puzzle (hcons puzzle h1 h2).1 (hcons puzzle h1 h2).2)
          (fun puzzle solution hsol hf => hd.2.2.2.2 puzzle solution hsol (hfits puzzle solution hsol hf))
    exact hfold (List.finRange 9) (false, prop) (fun _ _ h => h) (Nat.le_refl _)
      (fun h => by cases h) (fun _ h1 h2 => ⟨h1, h2⟩) (fun _ _ _ hf => hf)

private theorem drainHiddenDigit_done_state (acc : StepStatus × PropagateState) (d : Fin 9)
    (h1 : (drainHiddenDigit acc d).1 = .done) :
    acc.1 = .done ∧ (drainHiddenDigit acc d).2.state = acc.2.state := by
  rcases acc with ⟨st, prop⟩
  unfold drainHiddenDigit at h1 ⊢
  cases st with
  | contradiction => simp at h1
  | progress => simp at h1
  | done =>
    refine ⟨rfl, ?_⟩
    simp only [bne_self_eq_false, Bool.false_eq_true, beq_iff_eq, ↓reduceIte] at h1 ⊢
    by_cases hbit : (prop.hiddenDirty &&& (1 <<< UInt16.ofNat d.val)) = 0
    · simp [hbit]
    · simp only [hbit, ↓reduceIte] at h1 ⊢
      by_cases hhc : hasDigitHouseContradiction (prop.state.candidates d) = true
      · simp [hhc] at h1
      · simp only [hhc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        by_cases hnz : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) = true
        · simp only [hnz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          generalize List.finRange 81 = cells at h1 ⊢
          have hcs : ∀ (cs : List (Fin 81)) (b : StepStatus × PropagateState),
              (cs.foldl (fun x cell =>
                if x.fst = .contradiction then (.contradiction, x.snd)
                else if (!hasCellBit (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) cell) = true then (x.fst, x.snd)
                else if (!hasCellBit (x.snd.state.candidates d) cell) = true then (.contradiction, x.snd)
                else if hasCellBit x.snd.state.assigned cell = true then (x.fst, x.snd)
                else
                  if (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).fst = true then
                    (.progress, (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).snd)
                  else (.contradiction, (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).snd)) b).1 = .done →
              b.1 = .done ∧
              (cs.foldl (fun x cell =>
                if x.fst = .contradiction then (.contradiction, x.snd)
                else if (!hasCellBit (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) cell) = true then (x.fst, x.snd)
                else if (!hasCellBit (x.snd.state.candidates d) cell) = true then (.contradiction, x.snd)
                else if hasCellBit x.snd.state.assigned cell = true then (x.fst, x.snd)
                else
                  if (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).fst = true then
                    (.progress, (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).snd)
                  else (.contradiction, (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).snd)) b).2.state = b.2.state := by
            intro cs; induction cs with
            | nil => intro b hb; exact ⟨hb, rfl⟩
            | cons c cs' ih =>
              intro b hr
              dsimp only [List.foldl] at hr ⊢
              have hmid := ih _ hr
              rcases b with ⟨bs, bp⟩
              dsimp only at hmid
              cases bs with
              | contradiction => simp at hmid
              | progress =>
                simp only [reduceCtorEq, ↓reduceIte] at hmid
                split at hmid
                · cases hmid.1
                · split at hmid
                  · cases hmid.1
                  · split at hmid
                    · cases hmid.1
                    · split at hmid <;> cases hmid.1
              | done =>
                refine ⟨rfl, ?_⟩
                simp only [reduceCtorEq, ↓reduceIte] at hmid ⊢
                by_cases hc1 : (!hasCellBit (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) c) = true
                · simp only [hc1, ↓reduceIte] at hmid ⊢; exact hmid.2
                · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hmid ⊢
                  by_cases hc2 : (!hasCellBit (bp.state.candidates d) c) = true
                  · simp [hc2] at hmid
                  · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hmid ⊢
                    by_cases hc3 : hasCellBit bp.state.assigned c = true
                    · simp only [hc3, ↓reduceIte] at hmid ⊢; exact hmid.2
                    · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hmid
                      split at hmid <;> cases hmid.1
          exact (hcs cells (.done, _) h1).2
        · have hnzf : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) = false := by
            cases h' : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned)
            · rfl
            · exact absurd h' hnz
          simp [hnzf]

private theorem drainBoxLineDigit_false_state (acc : Bool × PropagateState) (d : Fin 9)
    (h1 : (drainBoxLineDigit acc d).1 = false) :
    acc.1 = false ∧ (drainBoxLineDigit acc d).2.state = acc.2.state := by
  rcases acc with ⟨ch, prop⟩
  unfold drainBoxLineDigit at h1 ⊢
  by_cases hbit : ((prop.boxDirty &&& (1 <<< UInt16.ofNat d.val)) == 0) = true
  · simp [hbit] at h1 ⊢; exact h1
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    rcases ha : applyBoxLineDigit (false, prop.state) (UInt8.ofNat (d.val + 1)) with ⟨sc, ns⟩
    rw [ha] at h1
    cases sc with
    | true => simp at h1
    | false => simp at h1 ⊢; exact h1

private theorem stepPropagateDirty_props (minBoxUnassigned : UInt8) (prop : PropagateState) :
    let res := stepPropagateDirty minBoxUnassigned prop
    (∀ d c, hasCellBit (res.2.state.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) ∧
    (progressMeasure res.2.state ≤ progressMeasure prop.state) ∧
    (res.1 = .progress → progressMeasure res.2.state < progressMeasure prop.state) ∧
    (res.1 = .done → hasContradiction res.2.state = false) ∧
    (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
      StateConsistent res.2.state ∧ StateMatchesPuzzle puzzle res.2.state) ∧
    (∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
      res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2.state) := by
  dsimp only
  unfold stepPropagateDirty
  have hn := drainNakedSingles_props prop
  rcases hne : drainNakedSingles prop with ⟨nst, nprop⟩
  rw [hne] at hn
  dsimp only at hn
  cases nst with
  | progress =>
    simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    simpa using hn
  | contradiction =>
    simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    simpa using hn
  | done =>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hall : allAssignedVec nprop.state.assigned = true
    · simp only [hall, ↓reduceIte]
      simpa using hn
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      have hh := drainHiddenSingles_props nprop
      rcases hhe : drainHiddenSingles nprop with ⟨hst, hprop⟩
      rw [hhe] at hh
      dsimp only at hh
      cases hst with
      | progress =>
        simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
        exact ⟨fun d c hc => hn.1 d c (hh.1 d c hc), Nat.le_trans hh.2.1 hn.2.1,
          (fun _ => Nat.lt_of_lt_of_le (hh.2.2.1 rfl) hn.2.1), (fun h => by cases h),
          fun p h1 h2 => hh.2.2.2.1 p (hn.2.2.2.2.1 p h1 h2).1 (hn.2.2.2.2.1 p h1 h2).2,
          fun p s hs hf => by simpa using hh.2.2.2.2 p s hs (hn.2.2.2.2.2 p s hs hf).2⟩
      | contradiction =>
        simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
        exact ⟨fun d c hc => hn.1 d c (hh.1 d c hc), Nat.le_trans hh.2.1 hn.2.1,
          (fun h => by cases h), (fun h => by cases h),
          fun p h1 h2 => hh.2.2.2.1 p (hn.2.2.2.2.1 p h1 h2).1 (hn.2.2.2.2.1 p h1 h2).2,
          fun p s hs hf => by simpa using hh.2.2.2.2 p s hs (hn.2.2.2.2.2 p s hs hf).2⟩
      | done =>
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hEqH : hprop.state = nprop.state := by
          have hfoldH : ∀ (ds : List (Fin 9)) (acc : StepStatus × PropagateState),
              (ds.foldl drainHiddenDigit acc).1 = .done →
              acc.1 = .done ∧ (ds.foldl drainHiddenDigit acc).2.state = acc.2.state := by
            intro ds; induction ds with
            | nil => intro acc ha; exact ⟨ha, rfl⟩
            | cons d rest ih =>
              intro acc hr
              dsimp only [List.foldl] at hr ⊢
              have h1 := ih _ hr
              have h2 := drainHiddenDigit_done_state acc d h1.1
              exact ⟨h2.1, h1.2.trans h2.2⟩
          unfold drainHiddenSingles at hhe
          by_cases h0 : (nprop.hiddenDirty == 0) = true
          · simp only [h0, ↓reduceIte] at hhe; cases hhe; rfl
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hhe
            have := (hfoldH (List.finRange 9) (.done, nprop) (by rw [hhe])).2
            rw [hhe] at this; exact this
        by_cases hskip : (minBoxUnassigned > 0 && unassignedCount hprop.state < minBoxUnassigned.toNat) = true
        · simp only [hskip, ↓reduceIte]
          have hnoH : hasContradiction hprop.state = false := by
            rw [hEqH]; exact hn.2.2.2.1 rfl
          exact ⟨fun d c hc => hn.1 d c (hh.1 d c hc),
            Nat.le_trans hh.2.1 hn.2.1,
            (fun h => by cases h),
            (fun _ => hnoH),
            fun p h1 h2 =>
              have h1' := hn.2.2.2.2.1 p h1 h2
              hh.2.2.2.1 p h1'.1 h1'.2,
            fun p s hs hf =>
              ⟨(fun h => by cases h), (hh.2.2.2.2 p s hs (hn.2.2.2.2.2 p s hs hf).2).2⟩⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          have hb := drainBoxLine_props hprop
          rcases hbe : drainBoxLine hprop with ⟨chg, bprop⟩
          rw [hbe] at hb
          dsimp only at hb
          cases chg with
          | true =>
            simp only [↓reduceIte]
            exact ⟨fun d c hc => hn.1 d c (hh.1 d c (hb.1 d c hc)),
              Nat.le_trans hb.2.1 (Nat.le_trans hh.2.1 hn.2.1),
              (fun _ => Nat.lt_of_lt_of_le (hb.2.2.1 rfl) (Nat.le_trans hh.2.1 hn.2.1)),
              (fun h => by cases h),
              fun p h1 h2 =>
                have h1' := hn.2.2.2.2.1 p h1 h2
                have h2' := hh.2.2.2.1 p h1'.1 h1'.2
                hb.2.2.2.1 p h2'.1 h2'.2,
              fun p s hs hf =>
                ⟨(fun h => by cases h), hb.2.2.2.2 p s hs (hh.2.2.2.2 p s hs (hn.2.2.2.2.2 p s hs hf).2).2⟩⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hEqB : bprop.state = hprop.state := by
              have hfoldB : ∀ (ds : List (Fin 9)) (acc : Bool × PropagateState),
                  (ds.foldl drainBoxLineDigit acc).1 = false →
                  acc.1 = false ∧ (ds.foldl drainBoxLineDigit acc).2.state = acc.2.state := by
                intro ds; induction ds with
                | nil => intro acc ha; exact ⟨ha, rfl⟩
                | cons d rest ih =>
                  intro acc hr
                  dsimp only [List.foldl] at hr ⊢
                  have h1 := ih _ hr
                  have h2 := drainBoxLineDigit_false_state acc d h1.1
                  exact ⟨h2.1, h1.2.trans h2.2⟩
              unfold drainBoxLine at hbe
              by_cases h0 : (hprop.boxDirty == 0) = true
              · simp only [h0, ↓reduceIte] at hbe; cases hbe; rfl
              · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hbe
                have := (hfoldB (List.finRange 9) (false, hprop) (by rw [hbe])).2
                rw [hbe] at this; exact this
            have hnoB : hasContradiction bprop.state = false := by
              rw [hEqB, hEqH]; exact hn.2.2.2.1 rfl
            exact ⟨fun d c hc => hn.1 d c (hh.1 d c (hb.1 d c hc)),
              Nat.le_trans hb.2.1 (Nat.le_trans hh.2.1 hn.2.1),
              (fun h => by cases h),
              (fun _ => hnoB),
              fun p h1 h2 =>
                have h1' := hn.2.2.2.2.1 p h1 h2
                have h2' := hh.2.2.2.1 p h1'.1 h1'.2
                hb.2.2.2.1 p h2'.1 h2'.2,
              fun p s hs hf =>
                ⟨(fun h => by cases h), hb.2.2.2.2 p s hs (hh.2.2.2.2 p s hs (hn.2.2.2.2.2 p s hs hf).2).2⟩⟩

private theorem propagateDirtyFuel_props (minBoxUnassigned : UInt8) :
    ∀ (fuel : Nat) (prop : PropagateState),
      let res := propagateDirtyFuel minBoxUnassigned fuel prop
      (∀ d c, hasCellBit (res.2.candidates d) c = true → hasCellBit (prop.state.candidates d) c = true) ∧
      (progressMeasure res.2 ≤ progressMeasure prop.state) ∧
      (res.1 = true → hasContradiction res.2 = false) ∧
      (∀ puzzle, StateConsistent prop.state → StateMatchesPuzzle puzzle prop.state →
        StateConsistent res.2 ∧ StateMatchesPuzzle puzzle res.2) ∧
      (progressMeasure prop.state < fuel →
        ∀ puzzle solution, ValidSolution puzzle solution → SolutionFitsState solution prop.state →
          res.1 = true ∧ SolutionFitsState solution res.2)
  | 0, prop => by
    unfold propagateDirtyFuel
    exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h),
      fun _ h1 h2 => ⟨h1, h2⟩, (fun h => by omega)⟩
  | fuel + 1, prop => by
    unfold propagateDirtyFuel
    have hs := stepPropagateDirty_props minBoxUnassigned prop
    rcases hse : stepPropagateDirty minBoxUnassigned prop with ⟨st, nextProp⟩
    rw [hse] at hs
    dsimp only at hs
    cases st with
    | progress =>
      have ih := propagateDirtyFuel_props minBoxUnassigned fuel nextProp
      have hlt := hs.2.2.1 rfl
      exact ⟨fun d c hc => hs.1 d c (ih.1 d c hc),
        Nat.le_trans ih.2.1 hs.2.1,
        ih.2.2.1,
        fun p h1 h2 => ih.2.2.2.1 p (hs.2.2.2.2.1 p h1 h2).1 (hs.2.2.2.2.1 p h1 h2).2,
        fun hfuel p s hsol hf => ih.2.2.2.2 (by omega) p s hsol (hs.2.2.2.2.2 p s hsol hf).2⟩
    | done =>
      exact ⟨hs.1, hs.2.1, (fun _ => hs.2.2.2.1 rfl), hs.2.2.2.2.1,
        fun _ p s hsol hf => ⟨rfl, (hs.2.2.2.2.2 p s hsol hf).2⟩⟩
    | contradiction =>
      exact ⟨hs.1, hs.2.1, (fun h => by cases h), hs.2.2.2.2.1,
        fun _ p s hsol hf => absurd rfl (hs.2.2.2.2.2 p s hsol hf).1⟩

theorem propagateWithDirty_cand_subset (state : State) (dirty : UInt16) (minBoxUnassigned : UInt8 := 0)
    (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((propagateWithDirty state dirty minBoxUnassigned).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true :=
  (propagateDirtyFuel_props minBoxUnassigned (progressMeasure state + 1) _).1 d c h

theorem propagateWithDirty_measure_le (state : State) (dirty : UInt16) (minBoxUnassigned : UInt8 := 0) :
    progressMeasure (propagateWithDirty state dirty minBoxUnassigned).2 ≤ progressMeasure state :=
  (propagateDirtyFuel_props minBoxUnassigned (progressMeasure state + 1) _).2.1

theorem propagateWithDirty_no_contradiction (state : State) (dirty : UInt16) (minBoxUnassigned : UInt8 := 0)
    (hok : (propagateWithDirty state dirty minBoxUnassigned).1 = true) :
    hasContradiction (propagateWithDirty state dirty minBoxUnassigned).2 = false :=
  (propagateDirtyFuel_props minBoxUnassigned (progressMeasure state + 1) _).2.2.1 hok

theorem propagateWithDirty_consistent (puzzle : Grid) (state : State) (dirty : UInt16)
    (minBoxUnassigned : UInt8 := 0)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    StateConsistent (propagateWithDirty state dirty minBoxUnassigned).2 ∧
    StateMatchesPuzzle puzzle (propagateWithDirty state dirty minBoxUnassigned).2 :=
  (propagateDirtyFuel_props minBoxUnassigned (progressMeasure state + 1) _).2.2.2.1 puzzle hcons hmatch

theorem propagateWithDirty_preserves (puzzle solution : Grid) (state : State) (dirty : UInt16)
    (minBoxUnassigned : UInt8 := 0)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    (propagateWithDirty state dirty minBoxUnassigned).1 = true ∧
    SolutionFitsState solution (propagateWithDirty state dirty minBoxUnassigned).2 :=
  (propagateDirtyFuel_props minBoxUnassigned (progressMeasure state + 1)
    { state := state, hiddenDirty := dirty, boxDirty := dirty }).2.2.2.2
    (Nat.lt_succ_self _) puzzle solution hsol hfits

end Qedoku
