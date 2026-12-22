namespace Qedoku

abbrev Grid := Fin 81 → UInt8

def fullDigitMask : UInt16 := 0x03fe

def digitBit (digit : UInt8) : UInt16 :=
  (1 : UInt16) <<< digit.toUInt16

def isValidDigit (digit : UInt8) : Bool :=
  (1 ≤ digit) && (digit ≤ 9)

def rowIndex (row column : Fin 9) : Fin 81 :=
  ⟨row.val * 9 + column.val, by omega⟩

def rowMask (grid : Grid) (row : Fin 9) : UInt16 :=
  (List.finRange 9).foldl
    (fun acc column => acc ||| digitBit (grid (rowIndex row column)))
    0

def isValidRow (solution : Grid) (row : UInt8) : Bool :=
  if h : row.toNat < 9 then
    let rowFin : Fin 9 := ⟨row.toNat, h⟩
    (List.finRange 9).all (fun column => isValidDigit (solution (rowIndex rowFin column))) &&
    (rowMask solution rowFin == fullDigitMask)
  else
    false

def ValidDigit (digit : UInt8) : Prop :=
  1 ≤ digit ∧ digit ≤ 9

def RowHasAllDigits (solution : Grid) (row : Fin 9) : Prop :=
  ∀ digit : Fin 9, ∃ column : Fin 9, solution (rowIndex row column) = UInt8.ofNat (digit.val + 1)

def ValidRow (solution : Grid) (row : UInt8) : Prop :=
  ∃ h : row.toNat < 9,
    let rowFin : Fin 9 := ⟨row.toNat, h⟩
    (∀ column : Fin 9, ValidDigit (solution (rowIndex rowFin column))) ∧
    RowHasAllDigits solution rowFin

private def hasBit (mask : UInt16) (bit : Nat) : Bool :=
  mask.toBitVec.getLsbD bit

private theorem fullDigitMask_hasBit (bit : Fin 16) :
    hasBit fullDigitMask bit.val = decide (1 ≤ bit.val ∧ bit.val ≤ 9) := by
  revert bit; decide

private theorem digitBit_hasBit (digit : Fin 9) (bit : Fin 16) :
    hasBit (digitBit (UInt8.ofNat (digit.val + 1))) bit.val = decide (bit.val = digit.val + 1) := by
  revert digit bit; decide

private theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact h

private theorem digitBit_of_valid (digit : UInt8) (hd : ValidDigit digit) (bit : Fin 16) :
    hasBit (digitBit digit) bit.val = decide (bit.val = digit.toNat) := by
  have h1 : 1 ≤ digit.toNat := hd.1
  have h9 : digit.toNat ≤ 9 := hd.2
  let d : Fin 9 := ⟨digit.toNat - 1, by omega⟩
  have heq : digit = UInt8.ofNat (d.val + 1) := by
    apply uint8_eq_of_toNat
    rw [UInt8.toNat_ofNat']; dsimp [d]; omega
  rw [heq, digitBit_hasBit]
  simp [d, Nat.sub_add_cancel h1]

private theorem foldl_or_hasBit (xs : List (Fin 9)) (cell : Fin 9 → UInt8) (acc : UInt16)
    (bit : Nat) :
    hasBit (xs.foldl (fun a i => a ||| digitBit (cell i)) acc) bit =
      (hasBit acc bit || xs.any (fun i => hasBit (digitBit (cell i)) bit)) := by
  induction xs generalizing acc with
  | nil => simp [hasBit]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.any_cons, hasBit, UInt16.toBitVec_or, BitVec.getLsbD_or, Bool.or_assoc]

private theorem rowMask_hasBit (solution : Grid) (row : Fin 9) (bit : Fin 16)
    (hvalid : ∀ column : Fin 9, ValidDigit (solution (rowIndex row column))) :
    hasBit (rowMask solution row) bit.val = true ↔
      ∃ column : Fin 9, (solution (rowIndex row column)).toNat = bit.val := by
  unfold rowMask
  rw [foldl_or_hasBit]
  have hzero : hasBit 0 bit.val = false := by simp [hasBit]
  simp only [hzero, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and]
  constructor <;> rintro ⟨column, h⟩ <;> refine ⟨column, ?_⟩
  · rw [digitBit_of_valid _ (hvalid column) bit, decide_eq_true_eq] at h
    exact h.symm
  · rw [digitBit_of_valid _ (hvalid column) bit, decide_eq_true_eq]
    exact h.symm

private theorem rowMask_eq_fullDigitMask_iff (solution : Grid) (row : Fin 9)
    (hvalid : ∀ column : Fin 9, ValidDigit (solution (rowIndex row column))) :
    rowMask solution row = fullDigitMask ↔ RowHasAllDigits solution row := by
  constructor
  · intro hmask digit
    have hbit : hasBit (rowMask solution row) (digit.val + 1) = true := by
      rw [hmask, fullDigitMask_hasBit ⟨digit.val + 1, by omega⟩]
      simp; omega
    obtain ⟨column, hcol⟩ := (rowMask_hasBit solution row ⟨digit.val + 1, by omega⟩ hvalid).mp hbit
    refine ⟨column, uint8_eq_of_toNat ?_⟩
    rw [UInt8.toNat_ofNat']; dsimp only at hcol; omega
  · intro hall
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change hasBit (rowMask solution row) k = hasBit fullDigitMask k
    rw [fullDigitMask_hasBit ⟨k, hk⟩]
    by_cases hrange : 1 ≤ k ∧ k ≤ 9
    · simp only [hrange, and_self, decide_true]
      obtain ⟨column, hcol⟩ := hall ⟨k - 1, by omega⟩
      apply (rowMask_hasBit solution row ⟨k, hk⟩ hvalid).mpr
      refine ⟨column, ?_⟩
      rw [hcol, UInt8.toNat_ofNat']; dsimp only; omega
    · simp only [hrange, decide_false]
      rw [Bool.eq_false_iff]
      intro hbit
      obtain ⟨column, hcol⟩ := (rowMask_hasBit solution row ⟨k, hk⟩ hvalid).mp hbit
      have h1 : 1 ≤ (solution (rowIndex row column)).toNat := (hvalid column).1
      have h9 : (solution (rowIndex row column)).toNat ≤ 9 := (hvalid column).2
      dsimp only at hcol
      omega

theorem isValidRow_iff_validRow (solution : Grid) (row : UInt8) :
    isValidRow solution row = true ↔ ValidRow solution row := by
  unfold isValidRow ValidRow
  by_cases h : row.toNat < 9
  · simp only [dite_eq_left h, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq, isValidDigit, decide_eq_true_eq]
    constructor
    · rintro ⟨hdigits, hmask⟩
      exact ⟨h, hdigits, (rowMask_eq_fullDigitMask_iff solution ⟨row.toNat, h⟩ hdigits).mp hmask⟩
    · rintro ⟨_, hdigits, hall⟩
      exact ⟨hdigits, (rowMask_eq_fullDigitMask_iff solution ⟨row.toNat, h⟩ hdigits).mpr hall⟩
  · simp [h]

end Qedoku
