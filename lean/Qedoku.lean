namespace Qedoku

abbrev Grid := Fin 81 → UInt8

def fullDigitMask : UInt16 := 0x03fe

def digitBit (digit : UInt8) : UInt16 :=
  (1 : UInt16) <<< digit.toUInt16

def isValidDigit (digit : UInt8) : Bool :=
  (1 ≤ digit) && (digit ≤ 9)

def rowIndex (row column : Fin 9) : Fin 81 :=
  ⟨row.val * 9 + column.val, by omega⟩

def columnIndex (column row : Fin 9) : Fin 81 :=
  ⟨row.val * 9 + column.val, by omega⟩

def boxIndex (box cell : Fin 9) : Fin 81 :=
  ⟨(box.val / 3) * 27 + (box.val % 3) * 3 + (cell.val / 3) * 9 + (cell.val % 3), by omega⟩

def unitMask (grid : Grid) (cellIndex : Fin 9 → Fin 81) : UInt16 :=
  (List.finRange 9).foldl
    (fun acc i => acc ||| digitBit (grid (cellIndex i)))
    0

def isValidUnit (solution : Grid) (unitIndex : Fin 9 → Fin 9 → Fin 81) (unit : UInt8) : Bool :=
  if h : unit.toNat < 9 then
    let unitFin : Fin 9 := ⟨unit.toNat, h⟩
    (List.finRange 9).all (fun i => isValidDigit (solution (unitIndex unitFin i))) &&
    (unitMask solution (unitIndex unitFin) == fullDigitMask)
  else
    false

def isValidRow (solution : Grid) (row : UInt8) : Bool :=
  isValidUnit solution rowIndex row

def isValidColumn (solution : Grid) (column : UInt8) : Bool :=
  isValidUnit solution columnIndex column

def isValidBox (solution : Grid) (box : UInt8) : Bool :=
  isValidUnit solution boxIndex box

def ValidDigit (digit : UInt8) : Prop :=
  1 ≤ digit ∧ digit ≤ 9

def UnitHasAllDigits (solution : Grid) (cellIndex : Fin 9 → Fin 81) : Prop :=
  ∀ digit : Fin 9, ∃ i : Fin 9, solution (cellIndex i) = UInt8.ofNat (digit.val + 1)

def ValidUnit (solution : Grid) (unitIndex : Fin 9 → Fin 9 → Fin 81) (unit : UInt8) : Prop :=
  ∃ h : unit.toNat < 9,
    let unitFin : Fin 9 := ⟨unit.toNat, h⟩
    (∀ i : Fin 9, ValidDigit (solution (unitIndex unitFin i))) ∧
    UnitHasAllDigits solution (unitIndex unitFin)

def ValidRow (solution : Grid) (row : UInt8) : Prop :=
  ValidUnit solution rowIndex row

def ValidColumn (solution : Grid) (column : UInt8) : Prop :=
  ValidUnit solution columnIndex column

def ValidBox (solution : Grid) (box : UInt8) : Prop :=
  ValidUnit solution boxIndex box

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

private theorem unitMask_hasBit (solution : Grid) (cellIndex : Fin 9 → Fin 81) (bit : Fin 16)
    (hvalid : ∀ i : Fin 9, ValidDigit (solution (cellIndex i))) :
    hasBit (unitMask solution cellIndex) bit.val = true ↔
      ∃ i : Fin 9, (solution (cellIndex i)).toNat = bit.val := by
  unfold unitMask
  rw [foldl_or_hasBit]
  have hzero : hasBit 0 bit.val = false := by simp [hasBit]
  simp only [hzero, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and]
  constructor <;> rintro ⟨i, h⟩ <;> refine ⟨i, ?_⟩
  · rw [digitBit_of_valid _ (hvalid i) bit, decide_eq_true_eq] at h
    exact h.symm
  · rw [digitBit_of_valid _ (hvalid i) bit, decide_eq_true_eq]
    exact h.symm

private theorem unitMask_eq_fullDigitMask_iff (solution : Grid) (cellIndex : Fin 9 → Fin 81)
    (hvalid : ∀ i : Fin 9, ValidDigit (solution (cellIndex i))) :
    unitMask solution cellIndex = fullDigitMask ↔ UnitHasAllDigits solution cellIndex := by
  constructor
  · intro hmask digit
    have hbit : hasBit (unitMask solution cellIndex) (digit.val + 1) = true := by
      rw [hmask, fullDigitMask_hasBit ⟨digit.val + 1, by omega⟩]
      simp; omega
    obtain ⟨i, hi⟩ := (unitMask_hasBit solution cellIndex ⟨digit.val + 1, by omega⟩ hvalid).mp hbit
    refine ⟨i, uint8_eq_of_toNat ?_⟩
    rw [UInt8.toNat_ofNat']; dsimp only at hi; omega
  · intro hall
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change hasBit (unitMask solution cellIndex) k = hasBit fullDigitMask k
    rw [fullDigitMask_hasBit ⟨k, hk⟩]
    by_cases hrange : 1 ≤ k ∧ k ≤ 9
    · simp only [hrange, and_self, decide_true]
      obtain ⟨i, hi⟩ := hall ⟨k - 1, by omega⟩
      apply (unitMask_hasBit solution cellIndex ⟨k, hk⟩ hvalid).mpr
      refine ⟨i, ?_⟩
      rw [hi, UInt8.toNat_ofNat']; dsimp only; omega
    · simp only [hrange, decide_false]
      rw [Bool.eq_false_iff]
      intro hbit
      obtain ⟨i, hi⟩ := (unitMask_hasBit solution cellIndex ⟨k, hk⟩ hvalid).mp hbit
      have h1 : 1 ≤ (solution (cellIndex i)).toNat := (hvalid i).1
      have h9 : (solution (cellIndex i)).toNat ≤ 9 := (hvalid i).2
      dsimp only at hi
      omega

private theorem isValidUnit_iff (solution : Grid) (unitIndex : Fin 9 → Fin 9 → Fin 81)
    (unit : UInt8) :
    isValidUnit solution unitIndex unit = true ↔ ValidUnit solution unitIndex unit := by
  unfold isValidUnit ValidUnit
  by_cases h : unit.toNat < 9
  · simp only [dite_eq_left h, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq, isValidDigit, decide_eq_true_eq]
    constructor
    · rintro ⟨hdigits, hmask⟩
      exact ⟨h, hdigits,
        (unitMask_eq_fullDigitMask_iff solution (unitIndex ⟨unit.toNat, h⟩) hdigits).mp hmask⟩
    · rintro ⟨_, hdigits, hall⟩
      exact ⟨hdigits,
        (unitMask_eq_fullDigitMask_iff solution (unitIndex ⟨unit.toNat, h⟩) hdigits).mpr hall⟩
  · simp [h]

theorem isValidRow_iff_validRow (solution : Grid) (row : UInt8) :
    isValidRow solution row = true ↔ ValidRow solution row :=
  isValidUnit_iff solution rowIndex row

theorem isValidColumn_iff_validColumn (solution : Grid) (column : UInt8) :
    isValidColumn solution column = true ↔ ValidColumn solution column :=
  isValidUnit_iff solution columnIndex column

theorem isValidBox_iff_validBox (solution : Grid) (box : UInt8) :
    isValidBox solution box = true ↔ ValidBox solution box :=
  isValidUnit_iff solution boxIndex box

end Qedoku
