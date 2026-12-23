import Qedoku.NakedSingles

namespace Qedoku

def rowBits : UInt32 := 0x000001ff
def box0Bits : UInt32 := 0x001c0e07
def box1Bits : UInt32 := box0Bits <<< 3
def box2Bits : UInt32 := box0Bits <<< 6

def keepSingleBit (v : BandVec) : BandVec :=
  fun band =>
    let w := v band
    if (w &&& (w - 1)) == 0 then w else 0

def rowSinglesOf (candidates : BandVec) : BandVec :=
  let r0 : BandVec := fun band => candidates band &&& rowBits
  let r1 : BandVec := fun band => (candidates band >>> 9) &&& rowBits
  let r2 : BandVec := fun band => (candidates band >>> 18) &&& rowBits
  fun band =>
    keepSingleBit r0 band ||| (keepSingleBit r1 band <<< 9) ||| (keepSingleBit r2 band <<< 18)

def boxSinglesOf (candidates : BandVec) : BandVec :=
  fun band =>
    keepSingleBit (fun b => candidates b &&& box0Bits) band |||
    keepSingleBit (fun b => candidates b &&& box1Bits) band |||
    keepSingleBit (fun b => candidates b &&& box2Bits) band

def colSinglesOf (candidates : BandVec) : BandVec :=
  let r0 : BandVec := fun band => candidates band &&& rowBits
  let r1 : BandVec := fun band => (candidates band >>> 9) &&& rowBits
  let r2 : BandVec := fun band => (candidates band >>> 18) &&& rowBits
  let bandOne : BandVec := fun band => r0 band ||| r1 band ||| r2 band
  let bandTwo : BandVec := fun band => (r0 band &&& r1 band) ||| ((r0 band ||| r1 band) &&& r2 band)
  let o0 := bandOne ⟨0, by omega⟩
  let o1 := bandOne ⟨1, by omega⟩
  let o2 := bandOne ⟨2, by omega⟩
  let colOne := o0 ||| o1 ||| o2
  let colTwo := bandTwo ⟨0, by omega⟩ ||| bandTwo ⟨1, by omega⟩ ||| bandTwo ⟨2, by omega⟩ |||
    (o0 &&& o1) ||| ((o0 ||| o1) &&& o2)
  let colUnique := colOne &&& (~~~colTwo)
  let colBand := colUnique ||| (colUnique <<< 9) ||| (colUnique <<< 18)
  fun band => candidates band &&& colBand

def hasDigitHouseContradiction (candidates : BandVec) : Bool :=
  let r0 : BandVec := fun band => candidates band &&& rowBits
  let r1 : BandVec := fun band => (candidates band >>> 9) &&& rowBits
  let r2 : BandVec := fun band => (candidates band >>> 18) &&& rowBits
  let bandOne : BandVec := fun band => r0 band ||| r1 band ||| r2 band
  let colOne := bandOne ⟨0, by omega⟩ ||| bandOne ⟨1, by omega⟩ ||| bandOne ⟨2, by omega⟩
  let bandZero (b : Fin 4) : Bool :=
    r0 b == 0 || r1 b == 0 || r2 b == 0 ||
    (candidates b &&& box0Bits) == 0 ||
    (candidates b &&& box1Bits) == 0 ||
    (candidates b &&& box2Bits) == 0
  colOne != rowBits || bandZero ⟨0, by omega⟩ || bandZero ⟨1, by omega⟩ || bandZero ⟨2, by omega⟩

def scanHiddenSinglesForDigit (candidates assigned : BandVec) : BandVec :=
  bandVecAnd (bandVecOr (bandVecOr (rowSinglesOf candidates) (boxSinglesOf candidates))
    (colSinglesOf candidates)) (bandVecAnd (bandVecNot assigned) allCellsMask)

def tryHiddenSingleDigit (acc : StepStatus × State) (digit : UInt8) : StepStatus × State :=
  if acc.1 != .done then
    acc
  else if hdigit : 1 ≤ digit.toNat ∧ digit.toNat ≤ 9 then
    let digitFin : Fin 9 := ⟨digit.toNat - 1, by omega⟩
    let singles := scanHiddenSinglesForDigit (acc.2.candidates digitFin) acc.2.assigned
    let cell := findFirstCell singles
    if cell == 81 then
      (.done, acc.2)
    else
      let (ok, nextState) := assignCell acc.2 cell digit
      if ok then (.progress, nextState) else (.contradiction, nextState)
  else
    (.contradiction, acc.2)

def stepHiddenSingle (state : State) : StepStatus × State :=
  if hasContradiction state then
    (.contradiction, state)
  else
    (List.finRange 9).foldl (fun acc d => tryHiddenSingleDigit acc (UInt8.ofNat (d.val + 1)))
      (.done, state)

private theorem nat_and_div_two (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem nat_and_sub_one_eq_zero_is_pow2 :
    ∀ n : Nat, 0 < n → (n &&& (n - 1)) = 0 → ∃ p : Nat, n = 2 ^ p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos hand
    by_cases hodd : n % 2 = 1
    · have hdiv : (n &&& (n - 1)) / 2 = n / 2 := by
        rw [nat_and_div_two]
        have h1 : (n - 1) / 2 = n / 2 := by omega
        rw [h1, Nat.and_self]
      rw [hand] at hdiv
      refine ⟨0, by omega⟩
    · have hhalfPos : 0 < n / 2 := by omega
      have hhalfLt : n / 2 < n := by omega
      have hhalfAnd : (n / 2 &&& (n / 2 - 1)) = 0 := by
        have hdiv := nat_and_div_two n (n - 1)
        rw [hand] at hdiv
        have h1 : (n - 1) / 2 = n / 2 - 1 := by omega
        rw [h1] at hdiv
        omega
      obtain ⟨p, hp⟩ := ih (n / 2) hhalfLt hhalfPos hhalfAnd
      refine ⟨p + 1, ?_⟩
      rw [Nat.pow_succ]; omega

theorem keepSingleBit_unique (w : UInt32) (h : (w &&& (w - 1)) = 0)
    (i j : Fin 32) (hi : w.toBitVec.getLsbD i.val = true) (hj : w.toBitVec.getLsbD j.val = true) :
    i = j := by
  have hwPos : 0 < w.toNat := by
    by_cases h0 : w.toNat = 0
    · have hw0 : w = 0 := by apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
      rw [hw0] at hi; simp at hi
    · omega
  have hle : (1 : UInt32) ≤ w := by exact hwPos
  have hsub : (w - 1).toNat = w.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le w 1 hle]; rfl
  have hnatAnd : (w.toNat &&& (w.toNat - 1)) = 0 := by
    have h1 := congrArg UInt32.toNat h
    rw [UInt32.toNat_and, hsub] at h1
    exact h1
  obtain ⟨p, hp⟩ := nat_and_sub_one_eq_zero_is_pow2 w.toNat hwPos hnatAnd
  have hi' : w.toNat.testBit i.val = true := by simpa [BitVec.getLsbD] using hi
  have hj' : w.toNat.testBit j.val = true := by simpa [BitVec.getLsbD] using hj
  rw [hp, Nat.testBit_two_pow] at hi' hj'
  have hip : p = i.val := by simpa using hi'
  have hjp : p = j.val := by simpa using hj'
  ext; omega

theorem rowBits_getLsbD (k : Fin 32) :
    rowBits.toBitVec.getLsbD k.val = decide (k.val < 9) := by
  revert k; decide

private theorem box0Bits_getLsbD (k : Fin 32) :
    box0Bits.toBitVec.getLsbD k.val = decide (k.val < 27 ∧ k.val % 9 < 3) := by
  revert k; decide

private theorem box1Bits_getLsbD (k : Fin 32) :
    box1Bits.toBitVec.getLsbD k.val = decide (k.val < 27 ∧ 3 ≤ k.val % 9 ∧ k.val % 9 < 6) := by
  revert k; decide

private theorem box2Bits_getLsbD (k : Fin 32) :
    box2Bits.toBitVec.getLsbD k.val = decide (k.val < 27 ∧ 6 ≤ k.val % 9) := by
  revert k; decide

theorem keepSingleBit_eq_true (v : BandVec) (band : Fin 4) (k : Fin 32)
    (h : (keepSingleBit v band).toBitVec.getLsbD k.val = true) :
    (v band &&& (v band - 1)) = 0 ∧ (v band).toBitVec.getLsbD k.val = true := by
  unfold keepSingleBit at h
  by_cases hs : ((v band &&& (v band - 1)) == 0) = true
  · simp only [hs, ↓reduceIte] at h
    exact ⟨by simpa using hs, h⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    simp at h

theorem shiftLeft9_getLsbD (x : UInt32) (k : Fin 32) :
    (x <<< 9).toBitVec.getLsbD k.val = (decide (9 ≤ k.val) && x.toBitVec.getLsbD (k.val - 9)) := by
  by_cases h9 : 9 ≤ k.val
  · simp [UInt32.toBitVec_shiftLeft, k.isLt, h9, show ¬(k.val < 9) by omega,
      BitVec.getLsbD_eq_getElem (by omega : k.val - 9 < 32)]
  · simp [UInt32.toBitVec_shiftLeft, k.isLt, h9, show k.val < 9 by omega]

theorem shiftLeft18_getLsbD (x : UInt32) (k : Fin 32) :
    (x <<< 18).toBitVec.getLsbD k.val = (decide (18 ≤ k.val) && x.toBitVec.getLsbD (k.val - 18)) := by
  by_cases h18 : 18 ≤ k.val
  · simp [UInt32.toBitVec_shiftLeft, k.isLt, h18, show ¬(k.val < 18) by omega,
      BitVec.getLsbD_eq_getElem (by omega : k.val - 18 < 32)]
  · simp [UInt32.toBitVec_shiftLeft, k.isLt, h18, show k.val < 18 by omega]

theorem shiftRight9_getLsbD (x : UInt32) (k : Fin 9) :
    (x >>> 9).toBitVec.getLsbD k.val = x.toBitVec.getLsbD (9 + k.val) := by
  simp [UInt32.toBitVec_shiftRight, Nat.add_comm]

theorem shiftRight18_getLsbD (x : UInt32) (k : Fin 9) :
    (x >>> 18).toBitVec.getLsbD k.val = x.toBitVec.getLsbD (18 + k.val) := by
  simp [UInt32.toBitVec_shiftRight, Nat.add_comm]

private theorem rowSingle_unique (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hrow : hasCellBit (rowSinglesOf (state.candidates d)) cell = true) :
    solution cell = UInt8.ofNat (d.val + 1) := by
  let r : Fin 9 := ⟨cell.val / 9, by omega⟩
  obtain ⟨hr, _, hall⟩ := hsol.1 r
  have hrNat : (UInt8.ofNat r.val).toNat = r.val := by rw [UInt8.toNat_ofNat']; omega
  have hrEq : (⟨(UInt8.ofNat r.val).toNat, hr⟩ : Fin 9) = r := by ext; exact hrNat
  rw [hrEq] at hall
  obtain ⟨col, hcol⟩ := hall d
  let solCell := rowIndex r col
  obtain ⟨hsolRng, hsolCand⟩ := hfits solCell
  have hsolDigit : (⟨(solution solCell).toNat - 1, by omega⟩ : Fin 9) = d := by
    ext; dsimp only; rw [hcol, UInt8.toNat_ofNat']; omega
  rw [hsolDigit] at hsolCand
  have hsameBand : cellBand solCell = cellBand cell := by
    ext; dsimp [cellBand, solCell, rowIndex, r]; omega
  have hsolPos : cellBitPos solCell = (cellBitPos cell / 9) * 9 + col.val := by
    dsimp [cellBitPos, solCell, rowIndex, r]; omega
  have hcellPos : cellBitPos cell < 27 := by unfold cellBitPos; omega
  unfold hasCellBit rowSinglesOf at hrow
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hrow
  rcases hrow with (h0 | h1) | h2
  · obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ (cellBand cell) ⟨cellBitPos cell, by omega⟩ h0
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨cellBitPos cell, by omega⟩,
      Bool.and_eq_true, decide_eq_true_eq] at hbit
    have hdiv0 : cellBitPos cell / 9 = 0 := by omega
    have hsolBit : (state.candidates d (cellBand cell) &&& rowBits).toBitVec.getLsbD col.val = true := by
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨col.val, by omega⟩,
        col.isLt, decide_true, Bool.and_true]
      unfold hasCellBit at hsolCand; rw [hsameBand, hsolPos, hdiv0] at hsolCand; simpa using hsolCand
    have heq := keepSingleBit_unique _ huniq ⟨cellBitPos cell, by omega⟩ ⟨col.val, by omega⟩
      (by simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨cellBitPos cell, by omega⟩,
        hbit.2, decide_true, Bool.and_true]; exact hbit.1) hsolBit
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hcellEq : solCell = cell := by ext; dsimp [solCell, rowIndex, r]; unfold cellBitPos at hval; omega
    rw [← hcellEq]; exact hcol
  · rw [shiftLeft9_getLsbD _ ⟨cellBitPos cell, by omega⟩] at h1
    obtain ⟨hge9, h1'⟩ := Bool.and_eq_true_iff.mp h1
    have hge9' : 9 ≤ cellBitPos cell := of_decide_eq_true hge9
    obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ (cellBand cell) ⟨cellBitPos cell - 9, by omega⟩ h1'
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨cellBitPos cell - 9, by omega⟩,
      Bool.and_eq_true, decide_eq_true_eq] at hbit
    have hdiv1 : cellBitPos cell / 9 = 1 := by omega
    have hsolBit : ((state.candidates d (cellBand cell) >>> 9) &&& rowBits).toBitVec.getLsbD col.val = true := by
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨col.val, by omega⟩,
        col.isLt, decide_true, Bool.and_true, shiftRight9_getLsbD _ col]
      unfold hasCellBit at hsolCand; rw [hsameBand, hsolPos, hdiv1] at hsolCand; simpa using hsolCand
    have heq := keepSingleBit_unique _ huniq ⟨cellBitPos cell - 9, by omega⟩ ⟨col.val, by omega⟩
      (by simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨cellBitPos cell - 9, by omega⟩,
        hbit.2, decide_true, Bool.and_true]; exact hbit.1) hsolBit
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hcellEq : solCell = cell := by
      ext; dsimp [solCell, rowIndex, r]; unfold cellBitPos at hval hge9'; omega
    rw [← hcellEq]; exact hcol
  · rw [shiftLeft18_getLsbD _ ⟨cellBitPos cell, by omega⟩] at h2
    obtain ⟨hge18, h2'⟩ := Bool.and_eq_true_iff.mp h2
    have hge18' : 18 ≤ cellBitPos cell := of_decide_eq_true hge18
    obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ (cellBand cell) ⟨cellBitPos cell - 18, by omega⟩ h2'
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨cellBitPos cell - 18, by omega⟩,
      Bool.and_eq_true, decide_eq_true_eq] at hbit
    have hdiv2 : cellBitPos cell / 9 = 2 := by omega
    have hsolBit : ((state.candidates d (cellBand cell) >>> 18) &&& rowBits).toBitVec.getLsbD col.val = true := by
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨col.val, by omega⟩,
        col.isLt, decide_true, Bool.and_true, shiftRight18_getLsbD _ col]
      unfold hasCellBit at hsolCand; rw [hsameBand, hsolPos, hdiv2] at hsolCand; simpa using hsolCand
    have heq := keepSingleBit_unique _ huniq ⟨cellBitPos cell - 18, by omega⟩ ⟨col.val, by omega⟩
      (by simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨cellBitPos cell - 18, by omega⟩,
        hbit.2, decide_true, Bool.and_true]; exact hbit.1) hsolBit
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hcellEq : solCell = cell := by
      ext; dsimp [solCell, rowIndex, r]; unfold cellBitPos at hval hge18'; omega
    rw [← hcellEq]; exact hcol

private theorem boxSingle_unique (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hbox : hasCellBit (boxSinglesOf (state.candidates d)) cell = true) :
    solution cell = UInt8.ofNat (d.val + 1) := by
  let box : Fin 9 := ⟨(cell.val / 27) * 3 + (cell.val % 9) / 3, by omega⟩
  obtain ⟨hb, _, hall⟩ := hsol.2.2.1 box
  have hbNat : (UInt8.ofNat box.val).toNat = box.val := by rw [UInt8.toNat_ofNat']; omega
  have hbEq : (⟨(UInt8.ofNat box.val).toNat, hb⟩ : Fin 9) = box := by ext; exact hbNat
  rw [hbEq] at hall
  obtain ⟨k, hk⟩ := hall d
  let solCell := boxIndex box k
  obtain ⟨hsolRng, hsolCand⟩ := hfits solCell
  have hsolDigit : (⟨(solution solCell).toNat - 1, by omega⟩ : Fin 9) = d := by
    ext; dsimp only; rw [hk, UInt8.toNat_ofNat']; omega
  rw [hsolDigit] at hsolCand
  have hsameBand : cellBand solCell = cellBand cell := by
    ext; dsimp [cellBand, solCell, boxIndex, box]; omega
  have hsolPosLt : cellBitPos solCell < 27 := by unfold cellBitPos; omega
  have hcellPosLt : cellBitPos cell < 27 := by unfold cellBitPos; omega
  have hsolBoxCol : cellBitPos solCell % 9 / 3 = (cell.val % 9) / 3 := by
    dsimp [cellBitPos, solCell, boxIndex, box]; omega
  unfold hasCellBit boxSinglesOf at hbox
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hbox
  rcases hbox with (h0 | h1) | h2
  · obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ (cellBand cell) ⟨cellBitPos cell, by omega⟩ h0
    have hbit' := hbit
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, box0Bits_getLsbD ⟨cellBitPos cell, by omega⟩,
      Bool.and_eq_true, decide_eq_true_eq] at hbit'
    have hsolBit : (state.candidates d (cellBand cell) &&& box0Bits).toBitVec.getLsbD (cellBitPos solCell) = true := by
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, box0Bits_getLsbD ⟨cellBitPos solCell, by omega⟩,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hsolPosLt, ?_⟩
      · unfold hasCellBit at hsolCand; rw [hsameBand] at hsolCand; exact hsolCand
      · unfold cellBitPos at hbit'; omega
    have heq := keepSingleBit_unique _ huniq ⟨cellBitPos cell, by omega⟩ ⟨cellBitPos solCell, by omega⟩
      hbit hsolBit
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hcellEq : solCell = cell := by
      ext; have hbval := congrArg Fin.val hsameBand; dsimp [cellBand] at hbval; dsimp [cellBitPos] at hval; omega
    rw [← hcellEq]; exact hk
  · obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ (cellBand cell) ⟨cellBitPos cell, by omega⟩ h1
    have hbit' := hbit
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, box1Bits_getLsbD ⟨cellBitPos cell, by omega⟩,
      Bool.and_eq_true, decide_eq_true_eq] at hbit'
    have hsolBit : (state.candidates d (cellBand cell) &&& box1Bits).toBitVec.getLsbD (cellBitPos solCell) = true := by
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, box1Bits_getLsbD ⟨cellBitPos solCell, by omega⟩,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hsolPosLt, ?_, ?_⟩
      · unfold hasCellBit at hsolCand; rw [hsameBand] at hsolCand; exact hsolCand
      · unfold cellBitPos at hbit'; omega
      · unfold cellBitPos at hbit'; omega
    have heq := keepSingleBit_unique _ huniq ⟨cellBitPos cell, by omega⟩ ⟨cellBitPos solCell, by omega⟩
      hbit hsolBit
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hcellEq : solCell = cell := by
      ext; have hbval := congrArg Fin.val hsameBand; dsimp [cellBand] at hbval; dsimp [cellBitPos] at hval; omega
    rw [← hcellEq]; exact hk
  · obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ (cellBand cell) ⟨cellBitPos cell, by omega⟩ h2
    have hbit' := hbit
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, box2Bits_getLsbD ⟨cellBitPos cell, by omega⟩,
      Bool.and_eq_true, decide_eq_true_eq] at hbit'
    have hsolBit : (state.candidates d (cellBand cell) &&& box2Bits).toBitVec.getLsbD (cellBitPos solCell) = true := by
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, box2Bits_getLsbD ⟨cellBitPos solCell, by omega⟩,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hsolPosLt, ?_⟩
      · unfold hasCellBit at hsolCand; rw [hsameBand] at hsolCand; exact hsolCand
      · unfold cellBitPos at hbit'; omega
    have heq := keepSingleBit_unique _ huniq ⟨cellBitPos cell, by omega⟩ ⟨cellBitPos solCell, by omega⟩
      hbit hsolBit
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hcellEq : solCell = cell := by
      ext; have hbval := congrArg Fin.val hsameBand; dsimp [cellBand] at hbval; dsimp [cellBitPos] at hval; omega
    rw [← hcellEq]; exact hk

private theorem colSingle_unique (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hcol : hasCellBit (colSinglesOf (state.candidates d)) cell = true) :
    solution cell = UInt8.ofNat (d.val + 1) := by
  unfold hasCellBit colSinglesOf at hcol
  let r0 : BandVec := fun band => state.candidates d band &&& rowBits
  let r1 : BandVec := fun band => (state.candidates d band >>> 9) &&& rowBits
  let r2 : BandVec := fun band => (state.candidates d band >>> 18) &&& rowBits
  let bandOne : BandVec := fun band => r0 band ||| r1 band ||| r2 band
  let bandTwo : BandVec := fun band => (r0 band &&& r1 band) ||| ((r0 band ||| r1 band) &&& r2 band)
  let o0 := bandOne ⟨0, by omega⟩
  let o1 := bandOne ⟨1, by omega⟩
  let o2 := bandOne ⟨2, by omega⟩
  let colOne := o0 ||| o1 ||| o2
  let colTwo := bandTwo ⟨0, by omega⟩ ||| bandTwo ⟨1, by omega⟩ ||| bandTwo ⟨2, by omega⟩ |||
    (o0 &&& o1) ||| ((o0 ||| o1) &&& o2)
  let colUnique := colOne &&& (~~~colTwo)
  let colBand := colUnique ||| (colUnique <<< 9) ||| (colUnique <<< 18)
  change (state.candidates d (cellBand cell) &&& colBand).toBitVec.getLsbD (cellBitPos cell) = true at hcol
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hcol
  obtain ⟨hcellCand, hcolBand⟩ := hcol
  let c : Fin 9 := ⟨cell.val % 9, by omega⟩
  have hcolUnique : colUnique.toBitVec.getLsbD c.val = true := by
    have hlt27 : cellBitPos cell < 27 := by unfold cellBitPos; omega
    have hlt32 : cellBitPos cell < 32 := by omega
    have hcu_lt9 : ∀ k : Fin 32, 9 ≤ k.val → colUnique.toBitVec.getLsbD k.val = false := by
      intro k hk
      simp only [colUnique, colOne, o0, o1, o2, bandOne, r0, r1, r2, UInt32.toBitVec_and,
        BitVec.getLsbD_and, UInt32.toBitVec_or, BitVec.getLsbD_or, rowBits_getLsbD k]
      have : ¬(k.val < 9) := by omega
      simp [this]
    simp only [colBand, UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hcolBand
    have hcval : c.val = cellBitPos cell % 9 := by dsimp [c, cellBitPos]; omega
    rcases hcolBand with (h0 | h1) | h2
    · by_cases hlt9 : cellBitPos cell < 9
      · have : c.val = cellBitPos cell := by omega
        rw [this]; exact h0
      · rw [hcu_lt9 ⟨cellBitPos cell, hlt32⟩ (by dsimp; omega)] at h0; cases h0
    · rw [shiftLeft9_getLsbD _ ⟨cellBitPos cell, hlt32⟩] at h1
      obtain ⟨hge9, h1'⟩ := Bool.and_eq_true_iff.mp h1
      have hge9' : 9 ≤ cellBitPos cell := of_decide_eq_true hge9
      by_cases hlt18 : cellBitPos cell < 18
      · have : c.val = cellBitPos cell - 9 := by omega
        rw [this]; exact h1'
      · rw [hcu_lt9 ⟨cellBitPos cell - 9, by omega⟩ (by dsimp; omega)] at h1'; cases h1'
    · rw [shiftLeft18_getLsbD _ ⟨cellBitPos cell, hlt32⟩] at h2
      obtain ⟨hge18, h2'⟩ := Bool.and_eq_true_iff.mp h2
      have hge18' : 18 ≤ cellBitPos cell := of_decide_eq_true hge18
      have : c.val = cellBitPos cell - 18 := by omega
      rw [this]; exact h2'
  have hcolTwoFalse : colTwo.toBitVec.getLsbD c.val = false := by
    simp only [colUnique, UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not,
      BitVec.getLsbD_not, Bool.and_eq_true] at hcolUnique
    simpa using hcolUnique.2.2
  obtain ⟨hc, _, hall⟩ := hsol.2.1 c
  have hcNat : (UInt8.ofNat c.val).toNat = c.val := by rw [UInt8.toNat_ofNat']; omega
  have hcEq : (⟨(UInt8.ofNat c.val).toNat, hc⟩ : Fin 9) = c := by ext; exact hcNat
  rw [hcEq] at hall
  obtain ⟨row, hrow⟩ := hall d
  let solCell := columnIndex c row
  obtain ⟨hsolRng, hsolCand⟩ := hfits solCell
  have hsolDigit : (⟨(solution solCell).toNat - 1, by omega⟩ : Fin 9) = d := by
    ext; dsimp only; rw [hrow, UInt8.toNat_ofNat']; omega
  rw [hsolDigit] at hsolCand
  have hrowBit : ∀ (x : Fin 81), x.val % 9 = c.val → hasCellBit (state.candidates d) x = true →
      (if (x.val / 9) % 3 = 0 then r0 (cellBand x)
       else if (x.val / 9) % 3 = 1 then r1 (cellBand x)
       else r2 (cellBand x)).toBitVec.getLsbD c.val = true := by
    intro x hxc hx
    have hpos : cellBitPos x = ((x.val / 9) % 3) * 9 + c.val := by unfold cellBitPos; omega
    unfold hasCellBit at hx; rw [hpos] at hx
    have hmod3 : (x.val / 9) % 3 = 0 ∨ (x.val / 9) % 3 = 1 ∨ (x.val / 9) % 3 = 2 := by omega
    rcases hmod3 with hm0 | hm1 | hm2
    · simp only [hm0, ↓reduceIte, r0, UInt32.toBitVec_and, BitVec.getLsbD_and,
        rowBits_getLsbD ⟨c.val, by omega⟩, c.isLt, decide_true, Bool.and_true]
      rw [hm0] at hx; simpa using hx
    · simp only [hm1, Nat.one_ne_zero, ↓reduceIte, r1, UInt32.toBitVec_and, BitVec.getLsbD_and,
        rowBits_getLsbD ⟨c.val, by omega⟩, c.isLt, decide_true, Bool.and_true, shiftRight9_getLsbD _ c]
      rw [hm1] at hx; simpa using hx
    · have hne0 : (x.val / 9) % 3 ≠ 0 := by omega
      have hne1 : (x.val / 9) % 3 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, r2, UInt32.toBitVec_and, BitVec.getLsbD_and,
        rowBits_getLsbD ⟨c.val, by omega⟩, c.isLt, decide_true, Bool.and_true, shiftRight18_getLsbD _ c]
      rw [hm2] at hx; simpa using hx
  have hbandOneOf : ∀ (x : Fin 81), x.val % 9 = c.val → hasCellBit (state.candidates d) x = true →
      (bandOne (cellBand x)).toBitVec.getLsbD c.val = true := by
    intro x hxc hx
    have hrb := hrowBit x hxc hx
    simp only [bandOne, UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true]
    split at hrb
    · exact Or.inl (Or.inl hrb)
    · split at hrb
      · exact Or.inl (Or.inr hrb)
      · exact Or.inr hrb
  have hsameCell : solCell = cell := by
    apply Classical.byContradiction
    intro hne
    have hsolCol : solCell.val % 9 = c.val := by dsimp [solCell, columnIndex, c]; omega
    have hcellCol : cell.val % 9 = c.val := rfl
    have hcolTwoTrue : colTwo.toBitVec.getLsbD c.val = true := by
      by_cases hsameBand : cellBand solCell = cellBand cell
      · have hbandTwoTrue : (bandTwo (cellBand cell)).toBitVec.getLsbD c.val = true := by
          have hr1 := hrowBit solCell hsolCol hsolCand
          have hr2 := hrowBit cell hcellCol hcellCand
          rw [hsameBand] at hr1
          have hdiffRow : (solCell.val / 9) % 3 ≠ (cell.val / 9) % 3 := by
            intro heq; apply hne; ext
            have hbval := congrArg Fin.val hsameBand; dsimp [cellBand] at hbval; omega
          simp only [bandTwo, UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and,
            BitVec.getLsbD_and, Bool.or_eq_true, Bool.and_eq_true]
          have hm1 : (solCell.val / 9) % 3 = 0 ∨ (solCell.val / 9) % 3 = 1 ∨ (solCell.val / 9) % 3 = 2 := by omega
          have hm2 : (cell.val / 9) % 3 = 0 ∨ (cell.val / 9) % 3 = 1 ∨ (cell.val / 9) % 3 = 2 := by omega
          rcases hm1 with a | a | a <;> rcases hm2 with b | b | b <;> simp only [a, b, ↓reduceIte] at hr1 hr2
          · exact absurd (by omega) hdiffRow
          · exact Or.inl ⟨hr1, hr2⟩
          · exact Or.inr ⟨Or.inl hr1, hr2⟩
          · exact Or.inl ⟨hr2, hr1⟩
          · exact absurd (by omega) hdiffRow
          · exact Or.inr ⟨Or.inr hr1, hr2⟩
          · exact Or.inr ⟨Or.inl hr2, hr1⟩
          · exact Or.inr ⟨Or.inr hr2, hr1⟩
          · exact absurd (by omega) hdiffRow
        simp only [colTwo, UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true]
        have hcb : (cellBand cell).val = 0 ∨ (cellBand cell).val = 1 ∨ (cellBand cell).val = 2 := by
          dsimp [cellBand]; omega
        rcases hcb with hb0 | hb1 | hb2
        · have : cellBand cell = ⟨0, by omega⟩ := by ext; exact hb0
          rw [this] at hbandTwoTrue; exact Or.inl (Or.inl (Or.inl (Or.inl hbandTwoTrue)))
        · have : cellBand cell = ⟨1, by omega⟩ := by ext; exact hb1
          rw [this] at hbandTwoTrue; exact Or.inl (Or.inl (Or.inl (Or.inr hbandTwoTrue)))
        · have : cellBand cell = ⟨2, by omega⟩ := by ext; exact hb2
          rw [this] at hbandTwoTrue; exact Or.inl (Or.inl (Or.inr hbandTwoTrue))
      · have hb1 := hbandOneOf solCell hsolCol hsolCand
        have hb2 := hbandOneOf cell hcellCol hcellCand
        simp only [colTwo, o0, o1, o2, UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and,
          BitVec.getLsbD_and, Bool.or_eq_true, Bool.and_eq_true]
        have hcb1 : (cellBand solCell).val = 0 ∨ (cellBand solCell).val = 1 ∨ (cellBand solCell).val = 2 := by
          dsimp [cellBand]; omega
        have hcb2 : (cellBand cell).val = 0 ∨ (cellBand cell).val = 1 ∨ (cellBand cell).val = 2 := by
          dsimp [cellBand]; omega
        rcases hcb1 with a | a | a <;> rcases hcb2 with b | b | b
        · exact absurd (by ext; omega) hsameBand
        · have ha : cellBand solCell = ⟨0, by omega⟩ := by ext; exact a
          have hb : cellBand cell = ⟨1, by omega⟩ := by ext; exact b
          rw [ha] at hb1; rw [hb] at hb2; exact Or.inl (Or.inr ⟨hb1, hb2⟩)
        · have ha : cellBand solCell = ⟨0, by omega⟩ := by ext; exact a
          have hb : cellBand cell = ⟨2, by omega⟩ := by ext; exact b
          rw [ha] at hb1; rw [hb] at hb2; exact Or.inr ⟨Or.inl hb1, hb2⟩
        · have ha : cellBand solCell = ⟨1, by omega⟩ := by ext; exact a
          have hb : cellBand cell = ⟨0, by omega⟩ := by ext; exact b
          rw [ha] at hb1; rw [hb] at hb2; exact Or.inl (Or.inr ⟨hb2, hb1⟩)
        · exact absurd (by ext; omega) hsameBand
        · have ha : cellBand solCell = ⟨1, by omega⟩ := by ext; exact a
          have hb : cellBand cell = ⟨2, by omega⟩ := by ext; exact b
          rw [ha] at hb1; rw [hb] at hb2; exact Or.inr ⟨Or.inr hb1, hb2⟩
        · have ha : cellBand solCell = ⟨2, by omega⟩ := by ext; exact a
          have hb : cellBand cell = ⟨0, by omega⟩ := by ext; exact b
          rw [ha] at hb1; rw [hb] at hb2; exact Or.inr ⟨Or.inl hb2, hb1⟩
        · have ha : cellBand solCell = ⟨2, by omega⟩ := by ext; exact a
          have hb : cellBand cell = ⟨1, by omega⟩ := by ext; exact b
          rw [ha] at hb1; rw [hb] at hb2; exact Or.inr ⟨Or.inr hb2, hb1⟩
        · exact absurd (by ext; omega) hsameBand
    rw [hcolTwoTrue] at hcolTwoFalse
    cases hcolTwoFalse
  rw [← hsameCell]
  exact hrow

theorem hasDigitHouseContradiction_false_of_fits (puzzle solution : Grid) (state : State) (d : Fin 9)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    hasDigitHouseContradiction (state.candidates d) = false := by
  have hrowNe : ∀ (b : Fin 3) (rowInBand : Fin 3),
      ((state.candidates d ⟨b.val, by omega⟩ >>> UInt32.ofNat (rowInBand.val * 9)) &&& rowBits) ≠ 0 := by
    intro b rowInBand hzero
    let r : Fin 9 := ⟨b.val * 3 + rowInBand.val, by omega⟩
    obtain ⟨hr, _, hall⟩ := hsol.1 r
    have hrNat : (UInt8.ofNat r.val).toNat = r.val := by rw [UInt8.toNat_ofNat']; omega
    have hrEq : (⟨(UInt8.ofNat r.val).toNat, hr⟩ : Fin 9) = r := by ext; exact hrNat
    rw [hrEq] at hall
    obtain ⟨col, hcol⟩ := hall d
    let solCell := rowIndex r col
    obtain ⟨hsolRng, hsolCand⟩ := hfits solCell
    have hsolDigit : (⟨(solution solCell).toNat - 1, by omega⟩ : Fin 9) = d := by
      ext; dsimp only; rw [hcol, UInt8.toNat_ofNat']; omega
    rw [hsolDigit] at hsolCand
    have hband : cellBand solCell = ⟨b.val, by omega⟩ := by
      ext; dsimp [cellBand, solCell, rowIndex, r]; omega
    have hpos : cellBitPos solCell = rowInBand.val * 9 + col.val := by
      dsimp [cellBitPos, solCell, rowIndex, r]; omega
    unfold hasCellBit at hsolCand
    rw [hband, hpos] at hsolCand
    have hbit : (((state.candidates d ⟨b.val, by omega⟩ >>> UInt32.ofNat (rowInBand.val * 9)) &&& rowBits).toBitVec).getLsbD col.val = true := by
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, rowBits_getLsbD ⟨col.val, by omega⟩,
        col.isLt, decide_true, Bool.and_true]
      rcases rowInBand with ⟨rv, hrv⟩
      have hrv012 : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
      rcases hrv012 with rfl | rfl | rfl
      · simpa using hsolCand
      · dsimp only; rw [show UInt32.ofNat (1 * 9) = (9 : UInt32) by decide, shiftRight9_getLsbD _ col]
        simpa using hsolCand
      · dsimp only; rw [show UInt32.ofNat (2 * 9) = (18 : UInt32) by decide, shiftRight18_getLsbD _ col]
        simpa using hsolCand
    rw [hzero] at hbit
    simp at hbit
  have hboxNe : ∀ (b : Fin 3) (boxInBand : Fin 3),
      (state.candidates d ⟨b.val, by omega⟩ &&&
        (if boxInBand.val == 0 then box0Bits else if boxInBand.val == 1 then box1Bits else box2Bits)) ≠ 0 := by
    intro b boxInBand hzero
    let box : Fin 9 := ⟨b.val * 3 + boxInBand.val, by omega⟩
    obtain ⟨hb, _, hall⟩ := hsol.2.2.1 box
    have hbNat : (UInt8.ofNat box.val).toNat = box.val := by rw [UInt8.toNat_ofNat']; omega
    have hbEq : (⟨(UInt8.ofNat box.val).toNat, hb⟩ : Fin 9) = box := by ext; exact hbNat
    rw [hbEq] at hall
    obtain ⟨idx, hidx⟩ := hall d
    let solCell := boxIndex box idx
    obtain ⟨hsolRng, hsolCand⟩ := hfits solCell
    have hsolDigit : (⟨(solution solCell).toNat - 1, by omega⟩ : Fin 9) = d := by
      ext; dsimp only; rw [hidx, UInt8.toNat_ofNat']; omega
    rw [hsolDigit] at hsolCand
    have hband : cellBand solCell = ⟨b.val, by omega⟩ := by
      ext; dsimp [cellBand, solCell, boxIndex, box]; omega
    have hpos : cellBitPos solCell = (idx.val / 3) * 9 + boxInBand.val * 3 + (idx.val % 3) := by
      dsimp [cellBitPos, solCell, boxIndex, box]; omega
    have hposLt : cellBitPos solCell < 32 := by unfold cellBitPos; omega
    unfold hasCellBit at hsolCand
    rw [hband] at hsolCand
    have hbit : ((state.candidates d ⟨b.val, by omega⟩ &&&
        (if boxInBand.val == 0 then box0Bits else if boxInBand.val == 1 then box1Bits else box2Bits)).toBitVec).getLsbD (cellBitPos solCell) = true := by
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, hsolCand, Bool.true_and]
      rcases boxInBand with ⟨bv, hbv⟩
      have hbv012 : bv = 0 ∨ bv = 1 ∨ bv = 2 := by omega
      rcases hbv012 with rfl | rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte, box0Bits_getLsbD ⟨cellBitPos solCell, hposLt⟩]
        simp only [decide_eq_true_eq]; dsimp only at hpos; rw [hpos]; omega
      · simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, box1Bits_getLsbD ⟨cellBitPos solCell, hposLt⟩]
        simp only [decide_eq_true_eq]; dsimp only at hpos; rw [hpos]; omega
      · simp only [beq_iff_eq, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte,
          box2Bits_getLsbD ⟨cellBitPos solCell, hposLt⟩]
        simp only [decide_eq_true_eq]; dsimp only at hpos; rw [hpos]; omega
    rw [hzero] at hbit
    simp at hbit
  have hcolEq :
      ((state.candidates d ⟨0, by omega⟩ &&& rowBits) |||
       ((state.candidates d ⟨0, by omega⟩ >>> 9) &&& rowBits) |||
       ((state.candidates d ⟨0, by omega⟩ >>> 18) &&& rowBits) |||
       ((state.candidates d ⟨1, by omega⟩ &&& rowBits) |||
        ((state.candidates d ⟨1, by omega⟩ >>> 9) &&& rowBits) |||
        ((state.candidates d ⟨1, by omega⟩ >>> 18) &&& rowBits)) |||
       ((state.candidates d ⟨2, by omega⟩ &&& rowBits) |||
        ((state.candidates d ⟨2, by omega⟩ >>> 9) &&& rowBits) |||
        ((state.candidates d ⟨2, by omega⟩ >>> 18) &&& rowBits))) = rowBits := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k hkLt
    let kf : Fin 32 := ⟨k, hkLt⟩
    by_cases hk : k < 9
    · have hrb : rowBits.toBitVec.getLsbD k = true := by
        have := rowBits_getLsbD kf; simpa [kf, hk] using this
      rw [hrb]
      let col : Fin 9 := ⟨k, hk⟩
      obtain ⟨hc, _, hall⟩ := hsol.2.1 col
      have hcNat : (UInt8.ofNat col.val).toNat = col.val := by rw [UInt8.toNat_ofNat']; omega
      have hcEq : (⟨(UInt8.ofNat col.val).toNat, hc⟩ : Fin 9) = col := by ext; exact hcNat
      rw [hcEq] at hall
      obtain ⟨r, hr⟩ := hall d
      let solCell := columnIndex col r
      obtain ⟨hsolRng, hsolCand⟩ := hfits solCell
      have hsolDigit : (⟨(solution solCell).toNat - 1, by omega⟩ : Fin 9) = d := by
        ext; dsimp only; rw [hr, UInt8.toNat_ofNat']; omega
      rw [hsolDigit] at hsolCand
      unfold hasCellBit at hsolCand
      have hbandVal : (cellBand solCell).val = r.val / 3 := by dsimp [cellBand, solCell, columnIndex]; omega
      have hposVal : cellBitPos solCell = (r.val % 3) * 9 + k := by
        dsimp [cellBitPos, solCell, columnIndex, col]; omega
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and, BitVec.getLsbD_and,
        hrb, Bool.and_true, Bool.or_eq_true]
      have hdiv : r.val / 3 = 0 ∨ r.val / 3 = 1 ∨ r.val / 3 = 2 := by omega
      have hmod : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
      rw [hposVal] at hsolCand
      rcases hdiv with hd0 | hd1 | hd2 <;> rcases hmod with hm0 | hm1 | hm2
      · have hb : cellBand solCell = ⟨0, by omega⟩ := by ext; exact hbandVal.trans hd0
        rw [hb, hm0] at hsolCand; left; left; left; left; simpa using hsolCand
      · have hb : cellBand solCell = ⟨0, by omega⟩ := by ext; exact hbandVal.trans hd0
        rw [hb, hm1] at hsolCand; left; left; left; right
        rw [show k = col.val from rfl, shiftRight9_getLsbD]; simpa [col] using hsolCand
      · have hb : cellBand solCell = ⟨0, by omega⟩ := by ext; exact hbandVal.trans hd0
        rw [hb, hm2] at hsolCand; left; left; right
        rw [show k = col.val from rfl, shiftRight18_getLsbD]; simpa [col] using hsolCand
      · have hb : cellBand solCell = ⟨1, by omega⟩ := by ext; exact hbandVal.trans hd1
        rw [hb, hm0] at hsolCand; left; right; left; left; simpa using hsolCand
      · have hb : cellBand solCell = ⟨1, by omega⟩ := by ext; exact hbandVal.trans hd1
        rw [hb, hm1] at hsolCand; left; right; left; right
        rw [show k = col.val from rfl, shiftRight9_getLsbD]; simpa [col] using hsolCand
      · have hb : cellBand solCell = ⟨1, by omega⟩ := by ext; exact hbandVal.trans hd1
        rw [hb, hm2] at hsolCand; left; right; right
        rw [show k = col.val from rfl, shiftRight18_getLsbD]; simpa [col] using hsolCand
      · have hb : cellBand solCell = ⟨2, by omega⟩ := by ext; exact hbandVal.trans hd2
        rw [hb, hm0] at hsolCand; right; left; left; simpa using hsolCand
      · have hb : cellBand solCell = ⟨2, by omega⟩ := by ext; exact hbandVal.trans hd2
        rw [hb, hm1] at hsolCand; right; left; right
        rw [show k = col.val from rfl, shiftRight9_getLsbD]; simpa [col] using hsolCand
      · have hb : cellBand solCell = ⟨2, by omega⟩ := by ext; exact hbandVal.trans hd2
        rw [hb, hm2] at hsolCand; right; right
        rw [show k = col.val from rfl, shiftRight18_getLsbD]; simpa [col] using hsolCand
    · have hrb : rowBits.toBitVec.getLsbD k = false := by
        have := rowBits_getLsbD kf; simpa [kf, hk] using this
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and, BitVec.getLsbD_and,
        hrb, Bool.and_false, Bool.or_self]
  unfold hasDigitHouseContradiction
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
  refine ⟨⟨⟨hcolEq, ?_⟩, ?_⟩, ?_⟩
  · refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using hrowNe ⟨0, by omega⟩ ⟨0, by omega⟩
    · simpa using hrowNe ⟨0, by omega⟩ ⟨1, by omega⟩
    · simpa using hrowNe ⟨0, by omega⟩ ⟨2, by omega⟩
    · simpa using hboxNe ⟨0, by omega⟩ ⟨0, by omega⟩
    · simpa using hboxNe ⟨0, by omega⟩ ⟨1, by omega⟩
    · simpa using hboxNe ⟨0, by omega⟩ ⟨2, by omega⟩
  · refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using hrowNe ⟨1, by omega⟩ ⟨0, by omega⟩
    · simpa using hrowNe ⟨1, by omega⟩ ⟨1, by omega⟩
    · simpa using hrowNe ⟨1, by omega⟩ ⟨2, by omega⟩
    · simpa using hboxNe ⟨1, by omega⟩ ⟨0, by omega⟩
    · simpa using hboxNe ⟨1, by omega⟩ ⟨1, by omega⟩
    · simpa using hboxNe ⟨1, by omega⟩ ⟨2, by omega⟩
  · refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using hrowNe ⟨2, by omega⟩ ⟨0, by omega⟩
    · simpa using hrowNe ⟨2, by omega⟩ ⟨1, by omega⟩
    · simpa using hrowNe ⟨2, by omega⟩ ⟨2, by omega⟩
    · simpa using hboxNe ⟨2, by omega⟩ ⟨0, by omega⟩
    · simpa using hboxNe ⟨2, by omega⟩ ⟨1, by omega⟩
    · simpa using hboxNe ⟨2, by omega⟩ ⟨2, by omega⟩

theorem scanHiddenSinglesForDigit_unique (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hhidden : hasCellBit (scanHiddenSinglesForDigit (state.candidates d) state.assigned) cell = true) :
    solution cell = UInt8.ofNat (d.val + 1) := by
  unfold scanHiddenSinglesForDigit hasCellBit bandVecAnd bandVecOr at hhidden
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_or, BitVec.getLsbD_or,
    Bool.and_eq_true, Bool.or_eq_true] at hhidden
  rcases hhidden.1 with (hrow | hbox) | hcol
  · exact rowSingle_unique puzzle solution state d cell hsol hfits hrow
  · exact boxSingle_unique puzzle solution state d cell hsol hfits hbox
  · exact colSingle_unique puzzle solution state d cell hsol hfits hcol

private theorem tryHiddenSingleDigit_preserves (puzzle solution : Grid) (acc : StepStatus × State)
    (d : Fin 9) (hsol : ValidSolution puzzle solution)
    (hne : acc.1 ≠ .contradiction) (hfits : SolutionFitsState solution acc.2) :
    let res := tryHiddenSingleDigit acc (UInt8.ofNat (d.val + 1))
    res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2 := by
  dsimp only
  unfold tryHiddenSingleDigit
  by_cases hdone : (acc.1 != .done) = true
  · simp only [hdone, ↓reduceIte]
    exact ⟨hne, hfits⟩
  · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
    have hdNat : (UInt8.ofNat (d.val + 1)).toNat = d.val + 1 := by rw [UInt8.toNat_ofNat']; omega
    have hdigit : 1 ≤ (UInt8.ofNat (d.val + 1)).toNat ∧ (UInt8.ofNat (d.val + 1)).toNat ≤ 9 := by omega
    have hdEq : (⟨(UInt8.ofNat (d.val + 1)).toNat - 1, by omega⟩ : Fin 9) = d := by ext; dsimp only; omega
    simp only [dite_eq_left hdigit, hdEq]
    by_cases hnone : (findFirstCell (scanHiddenSinglesForDigit (acc.2.candidates d) acc.2.assigned) == 81) = true
    · simp only [hnone, ↓reduceIte]
      exact ⟨by decide, hfits⟩
    · simp only [hnone, Bool.false_eq_true, ↓reduceIte]
      have hne81 : (findFirstCell (scanHiddenSinglesForDigit (acc.2.candidates d) acc.2.assigned)).toNat ≠ 81 := by
        intro heq; apply hnone; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
      have hle81 := findFirstCell_le (scanHiddenSinglesForDigit (acc.2.candidates d) acc.2.assigned)
      have hcellLt : (findFirstCell (scanHiddenSinglesForDigit (acc.2.candidates d) acc.2.assigned)).toNat < 81 := by omega
      let cellFin : Fin 81 := ⟨(findFirstCell (scanHiddenSinglesForDigit (acc.2.candidates d) acc.2.assigned)).toNat, hcellLt⟩
      have hcellByte : UInt8.ofNat cellFin.val =
          findFirstCell (scanHiddenSinglesForDigit (acc.2.candidates d) acc.2.assigned) := by
        apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
      have hhidden : hasCellBit (scanHiddenSinglesForDigit (acc.2.candidates d) acc.2.assigned) cellFin = true :=
        findFirstCell_spec _ hcellLt
      have hsolEq := scanHiddenSinglesForDigit_unique puzzle solution acc.2 d cellFin hsol hfits hhidden
      rw [← hsolEq, ← hcellByte]
      have hassign := assignCell_preserves puzzle solution acc.2 cellFin hsol hfits
      simp only [hassign.1, ↓reduceIte]
      exact ⟨by decide, hassign.2⟩

theorem stepHiddenSingle_preserves (puzzle solution : Grid) (state : State)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    let res := stepHiddenSingle state
    res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2 := by
  dsimp only
  unfold stepHiddenSingle
  have hnoContra := hasContradiction_false_of_fits solution state hfits
  simp only [hnoContra, Bool.false_eq_true, ↓reduceIte]
  suffices h : ∀ (ds : List (Fin 9)) (acc : StepStatus × State),
      acc.1 ≠ .contradiction → SolutionFitsState solution acc.2 →
      let res := ds.foldl (fun a d => tryHiddenSingleDigit a (UInt8.ofNat (d.val + 1))) acc
      res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2 by
    exact h (List.finRange 9) (.done, state) (fun h => by cases h) hfits
  intro ds
  induction ds with
  | nil => intro acc hne hf; exact ⟨hne, hf⟩
  | cons d rest ih =>
    intro acc hne hf
    rw [List.foldl_cons]
    have hnext := tryHiddenSingleDigit_preserves puzzle solution acc d hsol hne hf
    exact ih _ hnext.1 hnext.2

end Qedoku
