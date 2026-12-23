import Qedoku.BoxLine

namespace Qedoku

def stepPropagate (state : State) : StepStatus × State :=
  let (nakedStatus, nakedState) := stepNakedSingle state
  if nakedStatus != .done then
    (nakedStatus, nakedState)
  else
    let (hiddenStatus, hiddenState) := stepHiddenSingle nakedState
    if hiddenStatus != .done then
      (hiddenStatus, hiddenState)
    else
      stepBoxLine hiddenState

def unassignedCount (state : State) : Nat :=
  (List.finRange 81).countP (fun cell => !hasCellBit state.assigned cell)

def digitCandidateCount (v : BandVec) : Nat :=
  (List.finRange 81).countP (fun cell => hasCellBit v cell)

def candidateBitCount (state : State) : Nat :=
  ((List.finRange 9).map (fun d => digitCandidateCount (state.candidates d))).sum

def progressMeasure (state : State) : Nat :=
  unassignedCount state + candidateBitCount state

private theorem countP_le_of_imp {α : Type} :
    ∀ (xs : List α) (p q : α → Bool), (∀ x ∈ xs, p x = true → q x = true) →
      xs.countP p ≤ xs.countP q
  | [], _, _, _ => by simp
  | x :: xs, p, q, h => by
    simp only [List.countP_cons]
    have htail := countP_le_of_imp xs p q (fun y hy => h y (by simp [hy]))
    cases hp : p x with
    | false => cases hq : q x <;> simp <;> omega
    | true =>
      have hq : q x = true := h x (by simp) hp
      simp [hq]; omega

private theorem countP_lt_of_imp_exists {α : Type} :
    ∀ (xs : List α) (p q : α → Bool), (∀ x ∈ xs, p x = true → q x = true) →
      (∃ x ∈ xs, p x = false ∧ q x = true) →
      xs.countP p < xs.countP q
  | [], _, _, _, ⟨_, hmem, _, _⟩ => by cases hmem
  | x :: xs, p, q, h, ⟨y, hy, hpy, hqy⟩ => by
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hy with rfl | hys
    · have htail := countP_le_of_imp xs p q (fun z hz => h z (by simp [hz]))
      simp [hpy, hqy]; omega
    · have htail := countP_lt_of_imp_exists xs p q (fun z hz => h z (by simp [hz])) ⟨y, hys, hpy, hqy⟩
      cases hp : p x with
      | false => cases hq : q x <;> simp <;> omega
      | true =>
        have hq : q x = true := h x (by simp) hp
        simp [hq]; omega

private theorem sum_map_le {α : Type} :
    ∀ (xs : List α) (f g : α → Nat), (∀ x ∈ xs, f x ≤ g x) →
      (xs.map f).sum ≤ (xs.map g).sum
  | [], _, _, _ => by simp
  | x :: xs, f, g, h => by
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have htail := sum_map_le xs f g (fun y hy => h y (by simp [hy]))
    omega

private theorem sum_map_lt {α : Type} :
    ∀ (xs : List α) (f g : α → Nat), (∀ x ∈ xs, f x ≤ g x) →
      (∃ x ∈ xs, f x < g x) →
      (xs.map f).sum < (xs.map g).sum
  | [], _, _, _, ⟨_, hmem, _⟩ => by cases hmem
  | x :: xs, f, g, h, ⟨y, hy, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | hys
    · have htail := sum_map_le xs f g (fun z hz => h z (by simp [hz]))
      omega
    · have hx := h x (by simp)
      have htail := sum_map_lt xs f g (fun z hz => h z (by simp [hz])) ⟨y, hys, hlt⟩
      omega

private theorem shiftOne32_getLsbD_ge27 (pos : Fin 27) (k : Fin 32) (hk : 27 ≤ k.val) :
    ((1 : UInt32) <<< UInt32.ofNat pos.val).toBitVec.getLsbD k.val = false := by
  revert pos k hk; decide

theorem hasCellBit_of_vecNonZero_and_cellMask (v : BandVec) (cell : Fin 81)
    (h : vecNonZero (bandVecAnd v (cellMask cell)) = true) :
    hasCellBit v cell = true := by
  by_cases hb : hasCellBit v cell = true
  · exact hb
  · exfalso
    have hbf : hasCellBit v cell = false := by cases h' : hasCellBit v cell <;> simp_all
    have hzero : ∀ b : Fin 3, bandVecAnd v (cellMask cell) ⟨b.val, by omega⟩ = 0 := by
      intro b
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [bandVecAnd, UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_zero,
        BitVec.getLsbD_zero]
      unfold cellMask
      by_cases hcb : (⟨b.val, by omega⟩ : Fin 4) = cellBand cell
      · simp only [hcb, ↓reduceIte]
        have hbpLt : cellBitPos cell < 27 := by unfold cellBitPos; omega
        by_cases hk27 : k < 27
        · rw [shiftOne32_getLsbD ⟨cellBitPos cell, hbpLt⟩ ⟨k, hk27⟩]
          by_cases hpos : k = cellBitPos cell
          · simp only [hpos, decide_true, Bool.and_true]
            exact hbf
          · have hkne : (⟨k, hk27⟩ : Fin 27) ≠ ⟨cellBitPos cell, hbpLt⟩ := by
              intro heq; exact hpos (congrArg Fin.val heq)
            simp [hkne]
        · have hge27 : 27 ≤ (⟨k, hk⟩ : Fin 32).val := by dsimp; omega
          rw [shiftOne32_getLsbD_ge27 ⟨cellBitPos cell, hbpLt⟩ ⟨k, hk⟩ hge27, Bool.and_false]
      · simp [hcb]
    unfold vecNonZero at h
    rw [hzero ⟨0, by omega⟩, hzero ⟨1, by omega⟩, hzero ⟨2, by omega⟩] at h
    have h0 : ((0 : UInt32) ||| 0 ||| 0 != 0) = false := by decide
    rw [h0] at h; cases h

theorem assignCell_measure_lt (state : State) (cell : Fin 81) (digit : UInt8)
    (hunassigned : hasCellBit state.assigned cell = false)
    (hok : (assignCell state (UInt8.ofNat cell.val) digit).1 = true) :
    progressMeasure (assignCell state (UInt8.ofNat cell.val) digit).2 < progressMeasure state := by
  have hcellNat : (UInt8.ofNat cell.val).toNat = cell.val := by rw [UInt8.toNat_ofNat']; omega
  have hcellLt : (UInt8.ofNat cell.val).toNat < 81 := by omega
  have hcellEq : (⟨(UInt8.ofNat cell.val).toNat, hcellLt⟩ : Fin 81) = cell := by ext; exact hcellNat
  unfold assignCell at hok ⊢
  simp only [dite_eq_left hcellLt, hcellEq] at hok ⊢
  split at hok
  · rename_i hdigit
    simp only [dite_eq_left hdigit]
    split at hok
    · rename_i hnz
      simp only [hnz, ↓reduceIte]
      have hcandCell : hasCellBit (state.candidates ⟨digit.toNat - 1, by omega⟩) cell = true :=
        hasCellBit_of_vecNonZero_and_cellMask _ cell hnz
      have hunassLt : unassignedCount {
            candidates := fun d =>
              if d = ⟨digit.toNat - 1, by omega⟩ then
                bandVecOr (bandVecAnd (bandVecAnd (state.candidates d) (bandVecNot (cellMask cell)))
                  (peerClearMask cell)) (cellMask cell)
              else
                bandVecAnd (state.candidates d) (bandVecNot (cellMask cell))
            assigned := bandVecOr state.assigned (cellMask cell) } < unassignedCount state := by
        unfold unassignedCount
        apply countP_lt_of_imp_exists
        · intro c _ hc
          unfold hasCellBit bandVecOr at hc
          simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.not_or, Bool.and_eq_true] at hc
          exact hc.1
        · refine ⟨cell, List.mem_finRange cell, ?_, by simp [hunassigned]⟩
          have hm : hasCellBit (cellMask cell) cell = true := by rw [cellMask_hasCellBit]; simp
          unfold hasCellBit bandVecOr
          rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
          unfold hasCellBit at hm; rw [hm]; simp
      have hcandLe : candidateBitCount {
            candidates := fun d =>
              if d = ⟨digit.toNat - 1, by omega⟩ then
                bandVecOr (bandVecAnd (bandVecAnd (state.candidates d) (bandVecNot (cellMask cell)))
                  (peerClearMask cell)) (cellMask cell)
              else
                bandVecAnd (state.candidates d) (bandVecNot (cellMask cell))
            assigned := bandVecOr state.assigned (cellMask cell) } ≤ candidateBitCount state := by
        unfold candidateBitCount
        apply sum_map_le
        intro d _
        unfold digitCandidateCount
        apply countP_le_of_imp
        intro c _ hc
        dsimp only at hc
        by_cases hdeq : d = ⟨digit.toNat - 1, by omega⟩
        · simp only [hdeq, ↓reduceIte] at hc
          unfold hasCellBit bandVecOr bandVecAnd at hc
          simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and,
            BitVec.getLsbD_and, Bool.or_eq_true, Bool.and_eq_true] at hc
          rcases hc with hleft | hmask
          · rw [hdeq]; exact hleft.1.1
          · have hceq : cell = c := by
              have hm : hasCellBit (cellMask cell) c = true := hmask
              rw [cellMask_hasCellBit, decide_eq_true_eq] at hm; exact hm
            rw [hdeq, ← hceq]; exact hcandCell
        · simp only [hdeq, ↓reduceIte] at hc
          unfold hasCellBit bandVecAnd at hc
          rw [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hc
          exact hc.1
      unfold progressMeasure
      omega
    · cases hok
  · cases hok

theorem stepNakedSingle_done_eq (state : State)
    (hdone : (stepNakedSingle state).1 = .done) :
    (stepNakedSingle state).2 = state := by
  unfold stepNakedSingle at hdone ⊢
  by_cases hnc : hasContradiction state = true
  · simp [hnc] at hdone
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
    by_cases h81 : (findFirstCell (scanNakedSingles state) == 81) = true
    · simp [h81]
    · simp only [h81, Bool.false_eq_true, ↓reduceIte] at hdone
      by_cases hm0 : (cellCandidates state (findFirstCell (scanNakedSingles state)) == 0) = true
      · simp [hm0] at hdone
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hdone
        cases hok : (assignCell state (findFirstCell (scanNakedSingles state))
            (ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state))) + 1)).1 <;>
          simp [hok] at hdone

private theorem stepNakedSingle_measure_lt (state : State)
    (hprog : (stepNakedSingle state).1 = .progress) :
    progressMeasure (stepNakedSingle state).2 < progressMeasure state := by
  unfold stepNakedSingle at hprog ⊢
  by_cases hnc : hasContradiction state = true
  · simp [hnc] at hprog
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hprog ⊢
    by_cases h81 : (findFirstCell (scanNakedSingles state) == 81) = true
    · simp [h81] at hprog
    · simp only [h81, Bool.false_eq_true, ↓reduceIte] at hprog ⊢
      by_cases hm0 : (cellCandidates state (findFirstCell (scanNakedSingles state)) == 0) = true
      · simp [hm0] at hprog
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hprog ⊢
        have hlt81 : (findFirstCell (scanNakedSingles state)).toNat < 81 := by
          have hle := findFirstCell_le (scanNakedSingles state)
          have hne : (findFirstCell (scanNakedSingles state)).toNat ≠ 81 := by
            intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
          omega
        let cellFin : Fin 81 := ⟨(findFirstCell (scanNakedSingles state)).toNat, hlt81⟩
        have hcellByte : UInt8.ofNat cellFin.val = findFirstCell (scanNakedSingles state) := by
          apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
        have hnaked : hasCellBit (scanNakedSingles state) cellFin = true :=
          findFirstCell_spec _ hlt81
        have hunass : hasCellBit state.assigned cellFin = false := by
          unfold scanNakedSingles hasCellBit bandVecAnd bandVecNot at hnaked
          simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not,
            BitVec.getLsbD_not, Bool.and_eq_true] at hnaked
          simpa [hasCellBit] using hnaked.1.2.2
        cases hok : (assignCell state (findFirstCell (scanNakedSingles state))
            (ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state))) + 1)).1 with
        | false => simp [hok] at hprog
        | true =>
          simp only [↓reduceIte]
          rw [← hcellByte] at hok ⊢
          exact assignCell_measure_lt state cellFin _ hunass hok

private theorem tryHiddenSingleDigit_step (acc : StepStatus × State) (digit : UInt8) :
    let res := tryHiddenSingleDigit acc digit
    (acc.1 = .done → res.1 = .done → res.2 = acc.2) ∧
    (acc.1 = .done → res.1 = .progress → progressMeasure res.2 < progressMeasure acc.2) ∧
    (acc.1 = .progress → res = acc) := by
  dsimp only
  unfold tryHiddenSingleDigit
  refine ⟨?_, ?_, ?_⟩
  · intro hacc hres
    simp only [hacc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    by_cases hd : 1 ≤ digit.toNat ∧ digit.toNat ≤ 9
    · simp only [dite_eq_left hd] at hres ⊢
      by_cases h81 : (findFirstCell (scanHiddenSinglesForDigit
          (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned) == 81) = true
      · simp [h81]
      · simp only [h81, Bool.false_eq_true, ↓reduceIte] at hres
        cases hok : (assignCell acc.2 (findFirstCell (scanHiddenSinglesForDigit
            (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned)) digit).1 <;>
          simp [hok] at hres
    · simp [hd] at hres
  · intro hacc hres
    simp only [hacc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    by_cases hd : 1 ≤ digit.toNat ∧ digit.toNat ≤ 9
    · simp only [dite_eq_left hd] at hres ⊢
      by_cases h81 : (findFirstCell (scanHiddenSinglesForDigit
          (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned) == 81) = true
      · simp [h81] at hres
      · simp only [h81, Bool.false_eq_true, ↓reduceIte] at hres ⊢
        have hlt81 : (findFirstCell (scanHiddenSinglesForDigit
            (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned)).toNat < 81 := by
          have hle := findFirstCell_le (scanHiddenSinglesForDigit
            (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned)
          have hne : (findFirstCell (scanHiddenSinglesForDigit
              (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned)).toNat ≠ 81 := by
            intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
          omega
        let cellFin : Fin 81 := ⟨(findFirstCell (scanHiddenSinglesForDigit
          (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned)).toNat, hlt81⟩
        have hcellByte : UInt8.ofNat cellFin.val = findFirstCell (scanHiddenSinglesForDigit
            (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned) := by
          apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
        have hhid : hasCellBit (scanHiddenSinglesForDigit
            (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned) cellFin = true :=
          findFirstCell_spec _ hlt81
        have hunass : hasCellBit acc.2.assigned cellFin = false := by
          unfold scanHiddenSinglesForDigit hasCellBit bandVecAnd bandVecNot at hhid
          simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not,
            BitVec.getLsbD_not, Bool.and_eq_true] at hhid
          simpa [hasCellBit] using hhid.2.1.2
        cases hok : (assignCell acc.2 (findFirstCell (scanHiddenSinglesForDigit
            (acc.2.candidates ⟨digit.toNat - 1, by omega⟩) acc.2.assigned)) digit).1 with
        | false => simp [hok] at hres
        | true =>
          simp only [↓reduceIte]
          rw [← hcellByte] at hok ⊢
          exact assignCell_measure_lt acc.2 cellFin digit hunass hok
    · simp [hd] at hres
  · intro hacc
    simp [hacc]

private theorem foldl_tryHiddenSingleDigit_step (ds : List (Fin 9)) (acc : StepStatus × State) :
    let res := ds.foldl (fun a d => tryHiddenSingleDigit a (UInt8.ofNat (d.val + 1))) acc
    (acc.1 = .done → res.1 = .done → res.2 = acc.2) ∧
    (acc.1 = .done → res.1 = .progress → progressMeasure res.2 < progressMeasure acc.2) ∧
    (acc.1 = .progress → res = acc) := by
  induction ds generalizing acc with
  | nil =>
    dsimp only; simp only [List.foldl_nil]
    exact ⟨fun _ _ => trivial, fun h1 h2 => by simp [h1] at h2, fun _ => trivial⟩
  | cons d rest ih =>
    dsimp only
    rw [List.foldl_cons]
    have h1 := tryHiddenSingleDigit_step acc (UInt8.ofNat (d.val + 1))
    have h2 := ih (tryHiddenSingleDigit acc (UInt8.ofNat (d.val + 1)))
    dsimp only at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · intro hacc hres
      cases hmid : (tryHiddenSingleDigit acc (UInt8.ofNat (d.val + 1))).1 with
      | done => rw [h2.1 hmid hres, h1.1 hacc hmid]
      | progress =>
        have heq := h2.2.2 hmid
        rw [heq, hmid] at hres; cases hres
      | contradiction =>
        exfalso
        have hstay : ∀ (xs : List (Fin 9)) (a : StepStatus × State), a.1 = .contradiction →
            (xs.foldl (fun b x => tryHiddenSingleDigit b (UInt8.ofNat (x.val + 1))) a).1 = .contradiction := by
          intro xs
          induction xs with
          | nil => intro a ha; exact ha
          | cons y ys ihy =>
            intro a ha; rw [List.foldl_cons]
            apply ihy; unfold tryHiddenSingleDigit; simp [ha]
        rw [hstay rest _ hmid] at hres; cases hres
    · intro hacc hres
      cases hmid : (tryHiddenSingleDigit acc (UInt8.ofNat (d.val + 1))).1 with
      | done =>
        have hlt := h2.2.1 hmid hres
        rw [h1.1 hacc hmid] at hlt; exact hlt
      | progress =>
        rw [h2.2.2 hmid]; exact h1.2.1 hacc hmid
      | contradiction =>
        exfalso
        have hstay : ∀ (xs : List (Fin 9)) (a : StepStatus × State), a.1 = .contradiction →
            (xs.foldl (fun b x => tryHiddenSingleDigit b (UInt8.ofNat (x.val + 1))) a).1 = .contradiction := by
          intro xs
          induction xs with
          | nil => intro a ha; exact ha
          | cons y ys ihy =>
            intro a ha; rw [List.foldl_cons]
            apply ihy; unfold tryHiddenSingleDigit; simp [ha]
        rw [hstay rest _ hmid] at hres; cases hres
    · intro hacc
      have heq := h1.2.2 hacc
      rw [heq] at h2 ⊢
      exact h2.2.2 hacc

theorem stepHiddenSingle_done_eq (state : State)
    (hdone : (stepHiddenSingle state).1 = .done) :
    (stepHiddenSingle state).2 = state := by
  unfold stepHiddenSingle at hdone ⊢
  by_cases hnc : hasContradiction state = true
  · simp [hnc] at hdone
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
    exact (foldl_tryHiddenSingleDigit_step (List.finRange 9) (.done, state)).1 rfl hdone

private theorem stepHiddenSingle_measure_lt (state : State)
    (hprog : (stepHiddenSingle state).1 = .progress) :
    progressMeasure (stepHiddenSingle state).2 < progressMeasure state := by
  unfold stepHiddenSingle at hprog ⊢
  by_cases hnc : hasContradiction state = true
  · simp [hnc] at hprog
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hprog ⊢
    exact (foldl_tryHiddenSingleDigit_step (List.finRange 9) (.done, state)).2.1 rfl hprog

theorem reduceBoxLineForDigit_subset (v : BandVec) (cell : Fin 81)
    (h : hasCellBit (reduceBoxLineForDigit v) cell = true) :
    hasCellBit v cell = true := by
  unfold reduceBoxLineForDigit hasCellBit bandVecAnd at h
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at h
  exact h.1

theorem applyBoxLineDigit_measure (acc : Bool × State) (digit : UInt8) :
    let res := applyBoxLineDigit acc digit
    progressMeasure res.2 ≤ progressMeasure acc.2 ∧
    (acc.1 = false → res.1 = true → progressMeasure res.2 < progressMeasure acc.2) := by
  dsimp only
  unfold applyBoxLineDigit
  split
  · rename_i hdigit
    let dFin : Fin 9 := ⟨digit.toNat - 1, by omega⟩
    let prev := acc.2.candidates dFin
    let next := reduceBoxLineForDigit prev
    let nextState : State :=
      { acc.2 with candidates := fun d => if d = dFin then next else acc.2.candidates d }
    have hleD : ∀ d : Fin 9, digitCandidateCount (nextState.candidates d) ≤
        digitCandidateCount (acc.2.candidates d) := by
      intro d
      by_cases hdeq : d = dFin
      · simp only [nextState, hdeq, ↓reduceIte, digitCandidateCount]
        apply countP_le_of_imp
        intro c _ hc
        exact reduceBoxLineForDigit_subset prev c hc
      · simp [nextState, hdeq]
    have hle : progressMeasure nextState ≤ progressMeasure acc.2 := by
      unfold progressMeasure unassignedCount candidateBitCount
      have hsum := sum_map_le (List.finRange 9)
        (fun d => digitCandidateCount (nextState.candidates d))
        (fun d => digitCandidateCount (acc.2.candidates d))
        (fun d _ => hleD d)
      dsimp only [nextState] at hsum ⊢
      omega
    refine ⟨hle, ?_⟩
    intro haccF hresT
    simp only [haccF, Bool.false_or] at hresT
    obtain ⟨cell, hdiff⟩ := exists_cell_of_vecNonZero_and_allCellsMask _ hresT
    have hprevT : hasCellBit prev cell = true := by
      unfold hasCellBit at hdiff
      rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor] at hdiff
      cases hp : hasCellBit prev cell with
      | true => rfl
      | false =>
        have hn : hasCellBit next cell = false := by
          cases hn' : hasCellBit next cell with
          | false => rfl
          | true =>
            have := reduceBoxLineForDigit_subset prev cell hn'
            rw [hp] at this; cases this
        unfold hasCellBit at hp hn
        rw [hp, hn] at hdiff; cases hdiff
    have hnextF : hasCellBit next cell = false := by
      unfold hasCellBit at hdiff hprevT
      rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, hprevT] at hdiff
      cases hn : (next (cellBand cell)).toBitVec.getLsbD (cellBitPos cell) with
      | false => exact hn
      | true => rw [hn] at hdiff; cases hdiff
    have hltD : digitCandidateCount (nextState.candidates dFin) <
        digitCandidateCount (acc.2.candidates dFin) := by
      simp only [nextState, ↓reduceIte, digitCandidateCount]
      apply countP_lt_of_imp_exists
      · intro c _ hc; exact reduceBoxLineForDigit_subset prev c hc
      · exact ⟨cell, List.mem_finRange cell, hnextF, hprevT⟩
    have hunassEq : unassignedCount nextState = unassignedCount acc.2 := rfl
    have hsum := sum_map_lt (List.finRange 9)
      (fun d => digitCandidateCount (nextState.candidates d))
      (fun d => digitCandidateCount (acc.2.candidates d))
      (fun d _ => hleD d)
      ⟨dFin, List.mem_finRange dFin, hltD⟩
    change unassignedCount nextState + candidateBitCount nextState <
      unassignedCount acc.2 + candidateBitCount acc.2
    unfold candidateBitCount
    rw [hunassEq]; omega
  · exact ⟨Nat.le_refl _, fun h1 h2 => by rw [h1] at h2; cases h2⟩

theorem foldl_applyBoxLineDigit_measure (ds : List (Fin 9)) (acc : Bool × State) :
    let res := ds.foldl (fun a d => applyBoxLineDigit a (UInt8.ofNat (d.val + 1))) acc
    progressMeasure res.2 ≤ progressMeasure acc.2 ∧
    (acc.1 = false → res.1 = true → progressMeasure res.2 < progressMeasure acc.2) := by
  induction ds generalizing acc with
  | nil =>
    dsimp only; simp only [List.foldl_nil]
    exact ⟨Nat.le_refl _, fun h1 h2 => by rw [h1] at h2; cases h2⟩
  | cons d rest ih =>
    dsimp only
    rw [List.foldl_cons]
    have h1 := applyBoxLineDigit_measure acc (UInt8.ofNat (d.val + 1))
    have h2 := ih (applyBoxLineDigit acc (UInt8.ofNat (d.val + 1)))
    dsimp only at h1 h2
    refine ⟨Nat.le_trans h2.1 h1.1, ?_⟩
    intro haccF hresT
    cases hmid : (applyBoxLineDigit acc (UInt8.ofNat (d.val + 1))).1 with
    | false => exact Nat.lt_of_lt_of_le (h2.2 hmid hresT) h1.1
    | true => exact Nat.lt_of_le_of_lt h2.1 (h1.2 haccF hmid)

private theorem stepBoxLine_measure_lt (state : State)
    (hprog : (stepBoxLine state).1 = .progress) :
    progressMeasure (stepBoxLine state).2 < progressMeasure state := by
  unfold stepBoxLine at hprog ⊢
  by_cases hnc : hasContradiction state = true
  · simp [hnc] at hprog
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hprog ⊢
    rcases hfold : (List.finRange 9).foldl
        (fun acc d => applyBoxLineDigit acc (UInt8.ofNat (d.val + 1))) (false, state) with ⟨chg, nst⟩
    rw [hfold] at hprog ⊢
    dsimp only at hprog ⊢
    cases chg with
    | false => simp at hprog
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprog ⊢
      by_cases hnc2 : hasContradiction nst = true
      · simp [hnc2] at hprog
      · simp only [hnc2, Bool.false_eq_true, ↓reduceIte]
        have hlt := (foldl_applyBoxLineDigit_measure (List.finRange 9) (false, state)).2 rfl
        rw [hfold] at hlt
        exact hlt rfl

theorem stepPropagate_measure_lt (state : State)
    (hprog : (stepPropagate state).1 = .progress) :
    progressMeasure (stepPropagate state).2 < progressMeasure state := by
  unfold stepPropagate at hprog ⊢
  rcases hn : stepNakedSingle state with ⟨ns, nst⟩
  rw [hn] at hprog
  dsimp only at hprog ⊢
  cases ns with
  | progress =>
    simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    have hlt := stepNakedSingle_measure_lt state (by rw [hn])
    rw [hn] at hlt; exact hlt
  | contradiction => simp at hprog
  | done =>
    have hnsEq : nst = state := by
      have := stepNakedSingle_done_eq state (by rw [hn])
      rw [hn] at this; exact this
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hprog ⊢
    rw [hnsEq] at hprog ⊢
    rcases hh : stepHiddenSingle state with ⟨hs, hst⟩
    rw [hh] at hprog
    dsimp only at hprog ⊢
    cases hs with
    | progress =>
      simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      have hlt := stepHiddenSingle_measure_lt state (by rw [hh])
      rw [hh] at hlt; exact hlt
    | contradiction => simp at hprog
    | done =>
      have hhsEq : hst = state := by
        have := stepHiddenSingle_done_eq state (by rw [hh])
        rw [hh] at this; exact this
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hprog ⊢
      rw [hhsEq] at hprog ⊢
      exact stepBoxLine_measure_lt state hprog

theorem stepPropagate_preserves (puzzle solution : Grid) (state : State)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    let res := stepPropagate state
    res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2 := by
  dsimp only
  unfold stepPropagate
  have hn := stepNakedSingle_preserves puzzle solution state hsol hfits
  rcases hns : stepNakedSingle state with ⟨ns, nst⟩
  rw [hns] at hn
  dsimp only at hn ⊢
  cases ns with
  | progress =>
    simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    exact ⟨trivial, hn.2⟩
  | contradiction => exact absurd rfl hn.1
  | done =>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hh := stepHiddenSingle_preserves puzzle solution nst hsol hn.2
    rcases hhs : stepHiddenSingle nst with ⟨hs, hst⟩
    rw [hhs] at hh
    dsimp only at hh ⊢
    cases hs with
    | progress =>
      simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      exact ⟨trivial, hh.2⟩
    | contradiction => exact absurd rfl hh.1
    | done =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact stepBoxLine_preserves puzzle solution hst hsol hh.2

def propagateFuel : Nat → State → Bool × State
  | 0, state => (false, state)
  | fuel + 1, state =>
    match stepPropagate state with
    | (.progress, nextState) => propagateFuel fuel nextState
    | (.done, nextState) => (true, nextState)
    | (.contradiction, nextState) => (false, nextState)

def propagate (state : State) : Bool × State :=
  propagateFuel (progressMeasure state + 1) state

private theorem propagateFuel_eq_of_gt :
    ∀ (fuel1 fuel2 : Nat) (state : State),
      progressMeasure state < fuel1 → progressMeasure state < fuel2 →
      propagateFuel fuel1 state = propagateFuel fuel2 state
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | fuel1 + 1, fuel2 + 1, state, h1, h2 => by
    unfold propagateFuel
    rcases h : stepPropagate state with ⟨st, nextState⟩
    cases st with
    | progress =>
      have hlt := stepPropagate_measure_lt state (by rw [h])
      rw [h] at hlt; dsimp only at hlt
      exact propagateFuel_eq_of_gt fuel1 fuel2 nextState (by omega) (by omega)
    | done => rfl
    | contradiction => rfl

theorem propagate_unfold (state : State) :
    propagate state =
      match stepPropagate state with
      | (.progress, nextState) => propagate nextState
      | (.done, nextState) => (true, nextState)
      | (.contradiction, nextState) => (false, nextState) := by
  unfold propagate propagateFuel
  rcases h : stepPropagate state with ⟨st, nextState⟩
  cases st with
  | progress =>
    have hlt := stepPropagate_measure_lt state (by rw [h])
    rw [h] at hlt
    exact propagateFuel_eq_of_gt (progressMeasure state) (progressMeasure nextState + 1)
      nextState hlt (by omega)
  | done => rfl
  | contradiction => rfl

private theorem propagateFuel_preserves (puzzle solution : Grid) (hsol : ValidSolution puzzle solution) :
    ∀ (fuel : Nat) (state : State),
      progressMeasure state < fuel → SolutionFitsState solution state →
      let res := propagateFuel fuel state
      res.1 = true ∧ SolutionFitsState solution res.2
  | 0, _, hfuel, _ => by omega
  | fuel + 1, state, hfuel, hfits => by
    dsimp only
    unfold propagateFuel
    have hstep := stepPropagate_preserves puzzle solution state hsol hfits
    rcases h : stepPropagate state with ⟨st, nextState⟩
    rw [h] at hstep
    dsimp only at hstep
    cases st with
    | progress =>
      have hlt := stepPropagate_measure_lt state (by rw [h])
      rw [h] at hlt; dsimp only at hlt
      exact propagateFuel_preserves puzzle solution hsol fuel nextState (by omega) hstep.2
    | done => exact ⟨rfl, hstep.2⟩
    | contradiction => exact absurd rfl hstep.1

theorem propagate_preserves (puzzle solution : Grid) (state : State)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    let res := propagate state
    res.1 = true ∧ SolutionFitsState solution res.2 :=
  propagateFuel_preserves puzzle solution hsol (progressMeasure state + 1) state (by omega) hfits

end Qedoku
