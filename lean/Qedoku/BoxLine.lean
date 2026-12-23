import Qedoku.HiddenSingles

namespace Qedoku

def triadBits : UInt32 := 0x00000049

def boxCol0Bits : UInt32 := 0x00000007

def boxCol1Bits : UInt32 := 0x00000038

def boxCol2Bits : UInt32 := 0x000001c0

def expandTriads (t : BandVec) : BandVec :=
  fun band => t band ||| (t band <<< 1) ||| (t band <<< 2)

def otherTriads (t : BandVec) : BandVec :=
  fun band =>
    ((t band <<< 3) ||| (t band <<< 6) ||| (t band >>> 3) ||| (t band >>> 6)) &&& triadBits

def otherColsInBox (cols : UInt32) : UInt32 :=
  let left := cols &&& 0x00000049
  let mid := cols &&& 0x00000092
  let right := cols &&& 0x00000124
  (left <<< 1) ||| (left <<< 2) ||| (mid >>> 1) ||| (mid <<< 1) ||| (right >>> 2) ||| (right >>> 1)

def rowClearOf (candidates : BandVec) : BandVec :=
  let r0 : BandVec := fun band => candidates band &&& rowBits
  let r1 : BandVec := fun band => (candidates band >>> 9) &&& rowBits
  let r2 : BandVec := fun band => (candidates band >>> 18) &&& rowBits
  let m0 : BandVec := fun band => (r0 band ||| (r0 band >>> 1) ||| (r0 band >>> 2)) &&& triadBits
  let m1 : BandVec := fun band => (r1 band ||| (r1 band >>> 1) ||| (r1 band >>> 2)) &&& triadBits
  let m2 : BandVec := fun band => (r2 band ||| (r2 band >>> 1) ||| (r2 band >>> 2)) &&& triadBits
  let pointR0 := expandTriads (otherTriads (fun band => m0 band &&& (~~~(m1 band ||| m2 band))))
  let pointR1 := expandTriads (otherTriads (fun band => m1 band &&& (~~~(m0 band ||| m2 band))))
  let pointR2 := expandTriads (otherTriads (fun band => m2 band &&& (~~~(m0 band ||| m1 band))))
  let c0 := keepSingleBit m0
  let c1 := keepSingleBit m1
  let c2 := keepSingleBit m2
  let claimR0 := expandTriads (fun band => c1 band ||| c2 band)
  let claimR1 := expandTriads (fun band => c0 band ||| c2 band)
  let claimR2 := expandTriads (fun band => c0 band ||| c1 band)
  fun band =>
    (pointR0 band ||| claimR0 band) |||
    ((pointR1 band ||| claimR1 band) <<< 9) |||
    ((pointR2 band ||| claimR2 band) <<< 18)

def colClearOf (candidates : BandVec) : BandVec :=
  let r0 : BandVec := fun band => candidates band &&& rowBits
  let r1 : BandVec := fun band => (candidates band >>> 9) &&& rowBits
  let r2 : BandVec := fun band => (candidates band >>> 18) &&& rowBits
  let bandOne : BandVec := fun band => r0 band ||| r1 band ||| r2 band
  let o0 := bandOne ⟨0, by omega⟩
  let o1 := bandOne ⟨1, by omega⟩
  let o2 := bandOne ⟨2, by omega⟩
  let boxColPoint : BandVec := fun band =>
    keepSingleBit (fun b => bandOne b &&& boxCol0Bits) band |||
    keepSingleBit (fun b => bandOne b &&& boxCol1Bits) band |||
    keepSingleBit (fun b => bandOne b &&& boxCol2Bits) band
  let bp0 := boxColPoint ⟨0, by omega⟩
  let bp1 := boxColPoint ⟨1, by omega⟩
  let bp2 := boxColPoint ⟨2, by omega⟩
  let cc0 := otherColsInBox (o0 &&& (~~~(o1 ||| o2)))
  let cc1 := otherColsInBox (o1 &&& (~~~(o0 ||| o2)))
  let cc2 := otherColsInBox (o2 &&& (~~~(o0 ||| o1)))
  let colRowClear : BandVec := fun band =>
    if band.val = 0 then bp1 ||| bp2 ||| cc0
    else if band.val = 1 then bp0 ||| bp2 ||| cc1
    else if band.val = 2 then bp0 ||| bp1 ||| cc2
    else 0
  fun band => colRowClear band ||| (colRowClear band <<< 9) ||| (colRowClear band <<< 18)

def reduceBoxLineForDigit (candidates : BandVec) : BandVec :=
  bandVecAnd candidates (bandVecNot (bandVecOr (rowClearOf candidates) (colClearOf candidates)))

def applyBoxLineDigit (acc : Bool × State) (digit : UInt8) : Bool × State :=
  if hdigit : 1 ≤ digit.toNat ∧ digit.toNat ≤ 9 then
    let digitFin : Fin 9 := ⟨digit.toNat - 1, by omega⟩
    let prev := acc.2.candidates digitFin
    let next := reduceBoxLineForDigit prev
    let diff := bandVecAnd (fun band => prev band ^^^ next band) allCellsMask
    let updatedCandidates : Fin 9 → BandVec := fun d =>
      if d = digitFin then next else acc.2.candidates d
    (acc.1 || vecNonZero diff, { acc.2 with candidates := updatedCandidates })
  else
    acc

def stepBoxLine (state : State) : StepStatus × State :=
  if hasContradiction state then
    (.contradiction, state)
  else
    let (changed, nextState) :=
      (List.finRange 9).foldl (fun acc d => applyBoxLineDigit acc (UInt8.ofNat (d.val + 1)))
        (false, state)
    if !changed then
      (.done, nextState)
    else if hasContradiction nextState then
      (.contradiction, nextState)
    else
      (.progress, nextState)

private theorem triadBits_getLsbD (k : Fin 32) :
    triadBits.toBitVec.getLsbD k.val = decide (k.val = 0 ∨ k.val = 3 ∨ k.val = 6) := by
  revert k; decide

private theorem boxCol0Bits_getLsbD (k : Fin 32) :
    boxCol0Bits.toBitVec.getLsbD k.val = decide (k.val < 3) := by
  revert k; decide

private theorem boxCol1Bits_getLsbD (k : Fin 32) :
    boxCol1Bits.toBitVec.getLsbD k.val = decide (3 ≤ k.val ∧ k.val < 6) := by
  revert k; decide

private theorem boxCol2Bits_getLsbD (k : Fin 32) :
    boxCol2Bits.toBitVec.getLsbD k.val = decide (6 ≤ k.val ∧ k.val < 9) := by
  revert k; decide

private theorem shiftLeft_getLsbD (x s : UInt32) (hs : s.toNat < 32) (k : Fin 32) :
    (x <<< s).toBitVec.getLsbD k.val =
      (decide (s.toNat ≤ k.val) && x.toBitVec.getLsbD (k.val - s.toNat)) := by
  have hmod : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  by_cases hsk : s.toNat ≤ k.val
  · simp [UInt32.toBitVec_shiftLeft, hmod, k.isLt, hsk, show ¬(k.val < s.toNat) by omega,
      BitVec.getLsbD_eq_getElem (by omega : k.val - s.toNat < 32)]
  · simp [UInt32.toBitVec_shiftLeft, hmod, k.isLt, hsk, show k.val < s.toNat by omega]

private theorem shiftRight_getLsbD (x s : UInt32) (hs : s.toNat < 32) (k : Fin 32) :
    (x >>> s).toBitVec.getLsbD k.val = x.toBitVec.getLsbD (s.toNat + k.val) := by
  have hmod : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  simp [UInt32.toBitVec_shiftRight, hmod, Nat.add_comm]

private theorem expandTriads_bit_of_triadOnly (t : BandVec) (band : Fin 4)
    (ht : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 → (t band).toBitVec.getLsbD k.val = false)
    (k : Fin 32) (h : (expandTriads t band).toBitVec.getLsbD k.val = true) :
    k.val < 9 ∧ (t band).toBitVec.getLsbD ((k.val / 3) * 3) = true := by
  have hTriadOfTrue : ∀ m : Fin 32, (t band).toBitVec.getLsbD m.val = true →
      m.val = 0 ∨ m.val = 3 ∨ m.val = 6 := by
    intro m hm
    by_cases h0 : m.val = 0
    · exact Or.inl h0
    · by_cases h3 : m.val = 3
      · exact Or.inr (Or.inl h3)
      · by_cases h6 : m.val = 6
        · exact Or.inr (Or.inr h6)
        · rw [ht m h0 h3 h6] at hm; cases hm
  unfold expandTriads at h
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at h
  rcases h with (h0 | h1') | h2'
  · rcases hTriadOfTrue k h0 with hk | hk | hk <;> (rw [hk] at h0 ⊢; exact ⟨by omega, h0⟩)
  · rw [shiftLeft_getLsbD _ 1 (by decide) k, Bool.and_eq_true] at h1'
    simp only [show (1 : UInt32).toNat = 1 by decide] at h1'
    have hge : 1 ≤ k.val := of_decide_eq_true h1'.1
    rcases hTriadOfTrue ⟨k.val - 1, by omega⟩ h1'.2 with hk | hk | hk
    · have hk1 : k.val = 1 := by dsimp only at hk; omega
      dsimp only at hk; rw [hk] at h1'; rw [hk1]; exact ⟨by omega, h1'.2⟩
    · have hk4 : k.val = 4 := by dsimp only at hk; omega
      dsimp only at hk; rw [hk] at h1'; rw [hk4]; exact ⟨by omega, h1'.2⟩
    · have hk7 : k.val = 7 := by dsimp only at hk; omega
      dsimp only at hk; rw [hk] at h1'; rw [hk7]; exact ⟨by omega, h1'.2⟩
  · rw [shiftLeft_getLsbD _ 2 (by decide) k, Bool.and_eq_true] at h2'
    simp only [show (2 : UInt32).toNat = 2 by decide] at h2'
    have hge : 2 ≤ k.val := of_decide_eq_true h2'.1
    rcases hTriadOfTrue ⟨k.val - 2, by omega⟩ h2'.2 with hk | hk | hk
    · have hk2 : k.val = 2 := by dsimp only at hk; omega
      dsimp only at hk; rw [hk] at h2'; rw [hk2]; exact ⟨by omega, h2'.2⟩
    · have hk5 : k.val = 5 := by dsimp only at hk; omega
      dsimp only at hk; rw [hk] at h2'; rw [hk5]; exact ⟨by omega, h2'.2⟩
    · have hk8 : k.val = 8 := by dsimp only at hk; omega
      dsimp only at hk; rw [hk] at h2'; rw [hk8]; exact ⟨by omega, h2'.2⟩

private theorem otherTriads_triadOnly (t : BandVec) (band : Fin 4) (k : Fin 32)
    (h0 : k.val ≠ 0) (h3 : k.val ≠ 3) (h6 : k.val ≠ 6) :
    (otherTriads t band).toBitVec.getLsbD k.val = false := by
  unfold otherTriads
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, triadBits_getLsbD k]
  have hne : ¬(k.val = 0 ∨ k.val = 3 ∨ k.val = 6) := by omega
  rw [decide_eq_false hne, Bool.and_false]

private theorem otherTriads_exists_other (t : BandVec) (band : Fin 4)
    (ht : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 → (t band).toBitVec.getLsbD k.val = false)
    (b : Fin 3) (h : (otherTriads t band).toBitVec.getLsbD (b.val * 3) = true) :
    ∃ b' : Fin 3, b' ≠ b ∧ (t band).toBitVec.getLsbD (b'.val * 3) = true := by
  unfold otherTriads at h
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_or, BitVec.getLsbD_or,
    Bool.and_eq_true, Bool.or_eq_true] at h
  have h' := h.1
  rcases (show b.val = 0 ∨ b.val = 1 ∨ b.val = 2 by omega) with hb | hb | hb
  · rw [hb] at h'
    change (((t band <<< 3).toBitVec.getLsbD 0 = true ∨ (t band <<< 6).toBitVec.getLsbD 0 = true) ∨
      (t band >>> 3).toBitVec.getLsbD 0 = true) ∨ (t band >>> 6).toBitVec.getLsbD 0 = true at h'
    rw [shiftLeft_getLsbD _ 3 (by decide) ⟨0, by omega⟩,
      shiftLeft_getLsbD _ 6 (by decide) ⟨0, by omega⟩,
      shiftRight_getLsbD _ 3 (by decide) ⟨0, by omega⟩,
      shiftRight_getLsbD _ 6 (by decide) ⟨0, by omega⟩] at h'
    simp only [show (3 : UInt32).toNat = 3 by decide, show (6 : UInt32).toNat = 6 by decide,
      show ¬(3 ≤ 0) by omega, show ¬(6 ≤ 0) by omega, decide_false, Bool.false_and,
      Bool.false_eq_true, false_or] at h'
    rcases h' with h3 | h6
    · exact ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h3⟩
    · exact ⟨⟨2, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h6⟩
  · rw [hb] at h'
    change (((t band <<< 3).toBitVec.getLsbD 3 = true ∨ (t band <<< 6).toBitVec.getLsbD 3 = true) ∨
      (t band >>> 3).toBitVec.getLsbD 3 = true) ∨ (t band >>> 6).toBitVec.getLsbD 3 = true at h'
    rw [shiftLeft_getLsbD _ 3 (by decide) ⟨3, by omega⟩,
      shiftLeft_getLsbD _ 6 (by decide) ⟨3, by omega⟩,
      shiftRight_getLsbD _ 3 (by decide) ⟨3, by omega⟩,
      shiftRight_getLsbD _ 6 (by decide) ⟨3, by omega⟩] at h'
    simp only [show (3 : UInt32).toNat = 3 by decide, show (6 : UInt32).toNat = 6 by decide,
      show 3 ≤ 3 by omega, show ¬(6 ≤ 3) by omega, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, or_false] at h'
    rcases h' with (h0 | h6) | h9
    · exact ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h0⟩
    · exact ⟨⟨2, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h6⟩
    · rw [ht ⟨9, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)] at h9; cases h9
  · rw [hb] at h'
    change (((t band <<< 3).toBitVec.getLsbD 6 = true ∨ (t band <<< 6).toBitVec.getLsbD 6 = true) ∨
      (t band >>> 3).toBitVec.getLsbD 6 = true) ∨ (t band >>> 6).toBitVec.getLsbD 6 = true at h'
    rw [shiftLeft_getLsbD _ 3 (by decide) ⟨6, by omega⟩,
      shiftLeft_getLsbD _ 6 (by decide) ⟨6, by omega⟩,
      shiftRight_getLsbD _ 3 (by decide) ⟨6, by omega⟩,
      shiftRight_getLsbD _ 6 (by decide) ⟨6, by omega⟩] at h'
    simp only [show (3 : UInt32).toNat = 3 by decide, show (6 : UInt32).toNat = 6 by decide,
      show 3 ≤ 6 by omega, show 6 ≤ 6 by omega, decide_true, Bool.true_and] at h'
    rcases h' with ((h3 | h0) | h9) | h12
    · exact ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h3⟩
    · exact ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h0⟩
    · rw [ht ⟨9, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)] at h9; cases h9
    · rw [ht ⟨12, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)] at h12; cases h12

private theorem triadOcc_of_cell (candidates : BandVec) (cell : Fin 81)
    (h : hasCellBit candidates cell = true) :
    let r0 := candidates (cellBand cell) &&& rowBits
    let r1 := (candidates (cellBand cell) >>> 9) &&& rowBits
    let r2 := (candidates (cellBand cell) >>> 18) &&& rowBits
    let r := if (cell.val / 9) % 3 = 0 then r0 else if (cell.val / 9) % 3 = 1 then r1 else r2
    ((r ||| (r >>> 1) ||| (r >>> 2)) &&& triadBits).toBitVec.getLsbD (((cell.val % 9) / 3) * 3) = true := by
  dsimp only
  have hcol : cell.val % 9 < 9 := by omega
  have hpos : cellBitPos cell = ((cell.val / 9) % 3) * 9 + cell.val % 9 := by unfold cellBitPos; omega
  let r := if (cell.val / 9) % 3 = 0 then candidates (cellBand cell) &&& rowBits
    else if (cell.val / 9) % 3 = 1 then (candidates (cellBand cell) >>> 9) &&& rowBits
    else (candidates (cellBand cell) >>> 18) &&& rowBits
  have hr : r.toBitVec.getLsbD (cell.val % 9) = true := by
    dsimp only [r]
    unfold hasCellBit at h; rw [hpos] at h
    rcases (show (cell.val / 9) % 3 = 0 ∨ (cell.val / 9) % 3 = 1 ∨ (cell.val / 9) % 3 = 2 by omega) with hm | hm | hm
    · simp only [hm, ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and,
        rowBits_getLsbD ⟨cell.val % 9, by omega⟩, hcol, decide_true, Bool.and_true]
      rw [hm] at h; simpa using h
    · simp only [hm, Nat.one_ne_zero, ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and,
        rowBits_getLsbD ⟨cell.val % 9, by omega⟩, hcol, decide_true, Bool.and_true,
        shiftRight9_getLsbD _ ⟨cell.val % 9, hcol⟩]
      rw [hm] at h; simpa using h
    · have hne0 : (cell.val / 9) % 3 ≠ 0 := by omega
      have hne1 : (cell.val / 9) % 3 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and,
        rowBits_getLsbD ⟨cell.val % 9, by omega⟩, hcol, decide_true, Bool.and_true,
        shiftRight18_getLsbD _ ⟨cell.val % 9, hcol⟩]
      rw [hm] at h; simpa using h
  change ((r ||| (r >>> 1) ||| (r >>> 2)) &&& triadBits).toBitVec.getLsbD (((cell.val % 9) / 3) * 3) = true
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_or, BitVec.getLsbD_or,
    triadBits_getLsbD ⟨((cell.val % 9) / 3) * 3, by omega⟩, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨?_, by simp; omega⟩
  rw [shiftRight_getLsbD r 1 (by decide) ⟨((cell.val % 9) / 3) * 3, by omega⟩,
    shiftRight_getLsbD r 2 (by decide) ⟨((cell.val % 9) / 3) * 3, by omega⟩]
  simp only [show (1 : UInt32).toNat = 1 by decide, show (2 : UInt32).toNat = 2 by decide]
  rcases (show (cell.val % 9) % 3 = 0 ∨ (cell.val % 9) % 3 = 1 ∨ (cell.val % 9) % 3 = 2 by omega) with hrem | hrem | hrem
  · left; left
    have : ((cell.val % 9) / 3) * 3 = cell.val % 9 := by omega
    rw [this]; exact hr
  · left; right
    have : 1 + ((cell.val % 9) / 3) * 3 = cell.val % 9 := by omega
    rw [this]; exact hr
  · right
    have : 2 + ((cell.val % 9) / 3) * 3 = cell.val % 9 := by omega
    rw [this]; exact hr

private theorem leftColMask_getLsbD (k : Fin 32) :
    ((0x00000049 : UInt32).toBitVec.getLsbD k.val) = decide (k.val = 0 ∨ k.val = 3 ∨ k.val = 6) := by
  revert k; decide

private theorem midColMask_getLsbD (k : Fin 32) :
    ((0x00000092 : UInt32).toBitVec.getLsbD k.val) = decide (k.val = 1 ∨ k.val = 4 ∨ k.val = 7) := by
  revert k; decide

private theorem rightColMask_getLsbD (k : Fin 32) :
    ((0x00000124 : UInt32).toBitVec.getLsbD k.val) = decide (k.val = 2 ∨ k.val = 5 ∨ k.val = 8) := by
  revert k; decide

private theorem otherColsInBox_ge9 (cols : UInt32) (k : Fin 27) (hk : 9 ≤ k.val) :
    (otherColsInBox cols).toBitVec.getLsbD k.val = false := by
  unfold otherColsInBox
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
    shiftLeft_getLsbD _ 1 (by decide) ⟨k.val, by omega⟩,
    shiftLeft_getLsbD _ 2 (by decide) ⟨k.val, by omega⟩,
    shiftRight_getLsbD _ 1 (by decide) ⟨k.val, by omega⟩,
    shiftRight_getLsbD _ 2 (by decide) ⟨k.val, by omega⟩,
    show (1 : UInt32).toNat = 1 by decide,
    show (2 : UInt32).toNat = 2 by decide,
    UInt32.toBitVec_and, BitVec.getLsbD_and]
  have h1 : ((0x00000049 : UInt32).toBitVec.getLsbD (k.val - 1)) = false := by
    rw [leftColMask_getLsbD ⟨k.val - 1, by omega⟩]; simp; omega
  have h2 : ((0x00000049 : UInt32).toBitVec.getLsbD (k.val - 2)) = false := by
    rw [leftColMask_getLsbD ⟨k.val - 2, by omega⟩]; simp; omega
  have h3 : ((0x00000092 : UInt32).toBitVec.getLsbD (1 + k.val)) = false := by
    rw [midColMask_getLsbD ⟨1 + k.val, by omega⟩]; simp; omega
  have h4 : ((0x00000092 : UInt32).toBitVec.getLsbD (k.val - 1)) = false := by
    rw [midColMask_getLsbD ⟨k.val - 1, by omega⟩]; simp; omega
  have h5 : ((0x00000124 : UInt32).toBitVec.getLsbD (2 + k.val)) = false := by
    rw [rightColMask_getLsbD ⟨2 + k.val, by omega⟩]; simp; omega
  have h6 : ((0x00000124 : UInt32).toBitVec.getLsbD (1 + k.val)) = false := by
    rw [rightColMask_getLsbD ⟨1 + k.val, by omega⟩]; simp; omega
  rw [h1, h2, h3, h4, h5, h6]
  simp

private theorem otherColsInBox_exists_other (cols : UInt32) (c : Fin 9)
    (h : (otherColsInBox cols).toBitVec.getLsbD c.val = true) :
    ∃ c' : Fin 9, c'.val / 3 = c.val / 3 ∧ c' ≠ c ∧ cols.toBitVec.getLsbD c'.val = true := by
  unfold otherColsInBox at h
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
    shiftLeft_getLsbD _ 1 (by decide) ⟨c.val, by omega⟩,
    shiftLeft_getLsbD _ 2 (by decide) ⟨c.val, by omega⟩,
    shiftRight_getLsbD _ 1 (by decide) ⟨c.val, by omega⟩,
    shiftRight_getLsbD _ 2 (by decide) ⟨c.val, by omega⟩,
    show (1 : UInt32).toNat = 1 by decide,
    show (2 : UInt32).toNat = 2 by decide,
    UInt32.toBitVec_and, BitVec.getLsbD_and,
    Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · have hge : 1 ≤ c.val := of_decide_eq_true h1.1
    have hm := h1.2.2; rw [leftColMask_getLsbD ⟨c.val - 1, by omega⟩, decide_eq_true_eq] at hm
    dsimp only at hm
    refine ⟨⟨c.val - 1, by omega⟩, by dsimp; omega,
      fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h1.2.1⟩
  · have hge : 2 ≤ c.val := of_decide_eq_true h2.1
    have hm := h2.2.2; rw [leftColMask_getLsbD ⟨c.val - 2, by omega⟩, decide_eq_true_eq] at hm
    dsimp only at hm
    refine ⟨⟨c.val - 2, by omega⟩, by dsimp; omega,
      fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h2.2.1⟩
  · have hm := h3.2; rw [midColMask_getLsbD ⟨1 + c.val, by omega⟩, decide_eq_true_eq] at hm
    dsimp only at hm
    refine ⟨⟨1 + c.val, by omega⟩, by dsimp; omega,
      fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h3.1⟩
  · have hge : 1 ≤ c.val := of_decide_eq_true h4.1
    have hm := h4.2.2; rw [midColMask_getLsbD ⟨c.val - 1, by omega⟩, decide_eq_true_eq] at hm
    dsimp only at hm
    refine ⟨⟨c.val - 1, by omega⟩, by dsimp; omega,
      fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h4.2.1⟩
  · have hm := h5.2; rw [rightColMask_getLsbD ⟨2 + c.val, by omega⟩, decide_eq_true_eq] at hm
    dsimp only at hm
    refine ⟨⟨2 + c.val, by omega⟩, by dsimp; omega,
      fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h5.1⟩
  · have hm := h6.2; rw [rightColMask_getLsbD ⟨1 + c.val, by omega⟩, decide_eq_true_eq] at hm
    dsimp only at hm
    refine ⟨⟨1 + c.val, by omega⟩, by dsimp; omega,
      fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, h6.1⟩

private theorem boxPointRow_false (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hsolCell : solution cell = UInt8.ofNat (d.val + 1))
    (b' : Fin 3) (hbne : b'.val ≠ (cell.val % 9) / 3)
    (hzero : ∀ r : Fin 3, r.val ≠ (cell.val / 9) % 3 →
      let row := if r.val = 0 then state.candidates d (cellBand cell) &&& rowBits
        else if r.val = 1 then (state.candidates d (cellBand cell) >>> 9) &&& rowBits
        else (state.candidates d (cellBand cell) >>> 18) &&& rowBits
      ((row ||| (row >>> 1) ||| (row >>> 2)) &&& triadBits).toBitVec.getLsbD (b'.val * 3) = false) :
    False := by
  let box : Fin 9 := ⟨(cell.val / 27) * 3 + b'.val, by omega⟩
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
  have hsolBoxCol : (solCell.val % 9) / 3 = b'.val := by
    dsimp [solCell, boxIndex, box]; omega
  have hocc := triadOcc_of_cell (state.candidates d) solCell hsolCand
  dsimp only at hocc
  rw [hsameBand, hsolBoxCol] at hocc
  have hsameRowInBand : (solCell.val / 9) % 3 = (cell.val / 9) % 3 := by
    by_cases hsame : (solCell.val / 9) % 3 = (cell.val / 9) % 3
    · exact hsame
    · have hz := hzero ⟨(solCell.val / 9) % 3, by omega⟩ hsame
      dsimp only at hz
      rw [hz] at hocc; cases hocc
  have hpeer : isPeer cell solCell = true := by
    unfold isPeer
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨fun heq => by
      have hval := congrArg Fin.val heq; omega,
      Or.inl (Or.inl ?_)⟩
    have hbval := congrArg Fin.val hsameBand; dsimp [cellBand] at hbval; omega
  exact validSolution_peers_ne puzzle solution hsol cell solCell hpeer (by rw [hsolCell, hk])

private theorem rowClaimBox_false (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hsolCell : solution cell = UInt8.ofNat (d.val + 1))
    (r' : Fin 3) (hrne : r'.val ≠ (cell.val / 9) % 3)
    (hclaim :
      let m : BandVec := fun band =>
        let row := if r'.val = 0 then state.candidates d band &&& rowBits
          else if r'.val = 1 then (state.candidates d band >>> 9) &&& rowBits
          else (state.candidates d band >>> 18) &&& rowBits
        (row ||| (row >>> 1) ||| (row >>> 2)) &&& triadBits
      (keepSingleBit m (cellBand cell)).toBitVec.getLsbD (((cell.val % 9) / 3) * 3) = true) :
    False := by
  let rowFin : Fin 9 := ⟨(cell.val / 27) * 3 + r'.val, by omega⟩
  obtain ⟨hr, _, hall⟩ := hsol.1 rowFin
  have hrNat : (UInt8.ofNat rowFin.val).toNat = rowFin.val := by rw [UInt8.toNat_ofNat']; omega
  have hrEq : (⟨(UInt8.ofNat rowFin.val).toNat, hr⟩ : Fin 9) = rowFin := by ext; exact hrNat
  rw [hrEq] at hall
  obtain ⟨col, hcol⟩ := hall d
  let solCell := rowIndex rowFin col
  obtain ⟨hsolRng, hsolCand⟩ := hfits solCell
  have hsolDigit : (⟨(solution solCell).toNat - 1, by omega⟩ : Fin 9) = d := by
    ext; dsimp only; rw [hcol, UInt8.toNat_ofNat']; omega
  rw [hsolDigit] at hsolCand
  have hsameBand : cellBand solCell = cellBand cell := by
    ext; dsimp [cellBand, solCell, rowIndex, rowFin]; omega
  have hsolRowInBand : (solCell.val / 9) % 3 = r'.val := by
    dsimp [solCell, rowIndex, rowFin]; omega
  have hocc := triadOcc_of_cell (state.candidates d) solCell hsolCand
  dsimp only at hocc
  rw [hsameBand, hsolRowInBand] at hocc
  obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ (cellBand cell)
    ⟨((cell.val % 9) / 3) * 3, by omega⟩ hclaim
  have heq := keepSingleBit_unique _ huniq
    ⟨((cell.val % 9) / 3) * 3, by omega⟩
    ⟨((solCell.val % 9) / 3) * 3, by omega⟩ hbit hocc
  have hval := congrArg Fin.val heq; dsimp only at hval
  have hpeer : isPeer cell solCell = true := by
    unfold isPeer
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨fun heq => by
      have hval' := congrArg Fin.val heq; omega,
      Or.inr ⟨?_, by omega⟩⟩
    have hbval := congrArg Fin.val hsameBand; dsimp [cellBand] at hbval; omega
  exact validSolution_peers_ne puzzle solution hsol cell solCell hpeer (by rw [hsolCell, hcol])

private theorem rowClearOf_false (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hsolCell : solution cell = UInt8.ofNat (d.val + 1)) :
    hasCellBit (rowClearOf (state.candidates d)) cell = false := by
  rw [Bool.eq_false_iff]
  intro hclear
  unfold hasCellBit rowClearOf at hclear
  let band := cellBand cell
  let r0 : BandVec := fun b => state.candidates d b &&& rowBits
  let r1 : BandVec := fun b => (state.candidates d b >>> 9) &&& rowBits
  let r2 : BandVec := fun b => (state.candidates d b >>> 18) &&& rowBits
  let m0 : BandVec := fun b => (r0 b ||| (r0 b >>> 1) ||| (r0 b >>> 2)) &&& triadBits
  let m1 : BandVec := fun b => (r1 b ||| (r1 b >>> 1) ||| (r1 b >>> 2)) &&& triadBits
  let m2 : BandVec := fun b => (r2 b ||| (r2 b >>> 1) ||| (r2 b >>> 2)) &&& triadBits
  let c0 := keepSingleBit m0
  let c1 := keepSingleBit m1
  let c2 := keepSingleBit m2
  have hcTriad : ∀ (m : BandVec),
      (∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 → (m band).toBitVec.getLsbD k.val = false) →
      ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 →
      (keepSingleBit m band).toBitVec.getLsbD k.val = false := by
    intro m hm k h0 h3 h6
    unfold keepSingleBit; dsimp only
    split
    · exact hm k h0 h3 h6
    · simp
  have hm0T : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 → (m0 band).toBitVec.getLsbD k.val = false := by
    intro k h0 h3 h6
    dsimp only [m0]
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, triadBits_getLsbD k,
      decide_eq_false (by omega), Bool.and_false]
  have hm1T : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 → (m1 band).toBitVec.getLsbD k.val = false := by
    intro k h0 h3 h6
    dsimp only [m1]
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, triadBits_getLsbD k,
      decide_eq_false (by omega), Bool.and_false]
  have hm2T : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 → (m2 band).toBitVec.getLsbD k.val = false := by
    intro k h0 h3 h6
    dsimp only [m2]
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, triadBits_getLsbD k,
      decide_eq_false (by omega), Bool.and_false]
  have hposLt : cellBitPos cell < 27 := by unfold cellBitPos; omega
  have hcolEq : cell.val % 9 = cellBitPos cell % 9 := by unfold cellBitPos; omega
  have hrowEq : (cell.val / 9) % 3 = cellBitPos cell / 9 := by unfold cellBitPos; omega
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hclear
  rcases hclear with ((hp0 | hc0) | h1) | h2
  · obtain ⟨hlt9, hbit⟩ := expandTriads_bit_of_triadOnly _ band (otherTriads_triadOnly _ band)
      ⟨cellBitPos cell, by omega⟩ hp0
    dsimp only at hlt9
    have hrib : (cell.val / 9) % 3 = 0 := by omega
    have hbEq : ((cellBitPos cell / 3) * 3) = ((cell.val % 9) / 3) * 3 := by
      have : cellBitPos cell = cell.val % 9 := by unfold cellBitPos at *; omega
      rw [this]
    rw [hbEq] at hbit
    have ht0 : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 →
        (m0 band &&& (~~~(m1 band ||| m2 band))).toBitVec.getLsbD k.val = false := by
      intro k h0 h3 h6
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hm0T k h0 h3 h6, Bool.false_and]
    obtain ⟨b', hbne, htb'⟩ := otherTriads_exists_other _ band ht0 ⟨(cell.val % 9) / 3, by omega⟩ hbit
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
      UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_eq_true, Bool.and_eq_true] at htb'
    have hz12 : (m1 band).toBitVec.getLsbD (b'.val * 3) = false ∧
        (m2 band).toBitVec.getLsbD (b'.val * 3) = false := by
      have := htb'.2.2; simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this; exact this
    refine boxPointRow_false puzzle solution state d cell hsol hfits hsolCell b'
      (fun heq => hbne (by ext; exact heq)) (fun r hr => ?_)
    rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
    · omega
    · simp only [hr1, Nat.one_ne_zero, ↓reduceIte]; exact hz12.1
    · have hne0 : r.val ≠ 0 := by omega
      have hne1 : r.val ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]; exact hz12.2
  · have hc12T : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 →
        (c1 band ||| c2 band).toBitVec.getLsbD k.val = false := by
      intro k h0 h3 h6
      rw [UInt32.toBitVec_or, BitVec.getLsbD_or, hcTriad m1 hm1T k h0 h3 h6,
        hcTriad m2 hm2T k h0 h3 h6, Bool.false_or]
    obtain ⟨hlt9, hbit⟩ := expandTriads_bit_of_triadOnly _ band hc12T ⟨cellBitPos cell, by omega⟩ hc0
    dsimp only at hlt9
    have hrib : (cell.val / 9) % 3 = 0 := by omega
    have hbEq : ((cellBitPos cell / 3) * 3) = ((cell.val % 9) / 3) * 3 := by
      have : cellBitPos cell = cell.val % 9 := by unfold cellBitPos at *; omega
      rw [this]
    rw [hbEq, UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hbit
    rcases hbit with hbit1 | hbit2
    · exact rowClaimBox_false puzzle solution state d cell hsol hfits hsolCell ⟨1, by omega⟩
        (by dsimp; omega) hbit1
    · exact rowClaimBox_false puzzle solution state d cell hsol hfits hsolCell ⟨2, by omega⟩
        (by dsimp; omega) hbit2
  · rw [shiftLeft9_getLsbD _ ⟨cellBitPos cell, by omega⟩] at h1
    obtain ⟨hge9, h1'⟩ := Bool.and_eq_true_iff.mp h1
    have hge9' : 9 ≤ cellBitPos cell := of_decide_eq_true hge9
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at h1'
    rcases h1' with hp1 | hc1
    · obtain ⟨hlt9, hbit⟩ := expandTriads_bit_of_triadOnly _ band (otherTriads_triadOnly _ band)
        ⟨cellBitPos cell - 9, by omega⟩ hp1
      dsimp only at hlt9
      have hrib : (cell.val / 9) % 3 = 1 := by omega
      have hbEq : (((cellBitPos cell - 9) / 3) * 3) = ((cell.val % 9) / 3) * 3 := by
        have : cellBitPos cell - 9 = cell.val % 9 := by unfold cellBitPos at *; omega
        rw [this]
      rw [hbEq] at hbit
      have ht1 : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 →
          (m1 band &&& (~~~(m0 band ||| m2 band))).toBitVec.getLsbD k.val = false := by
        intro k h0 h3 h6
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hm1T k h0 h3 h6, Bool.false_and]
      obtain ⟨b', hbne, htb'⟩ := otherTriads_exists_other _ band ht1 ⟨(cell.val % 9) / 3, by omega⟩ hbit
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
        UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_eq_true, Bool.and_eq_true] at htb'
      have hz02 : (m0 band).toBitVec.getLsbD (b'.val * 3) = false ∧
          (m2 band).toBitVec.getLsbD (b'.val * 3) = false := by
        have := htb'.2.2; simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this; exact this
      refine boxPointRow_false puzzle solution state d cell hsol hfits hsolCell b'
        (fun heq => hbne (by ext; exact heq)) (fun r hr => ?_)
      rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
      · simp only [hr0, ↓reduceIte]; exact hz02.1
      · omega
      · have hne0 : r.val ≠ 0 := by omega
        have hne1 : r.val ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceIte]; exact hz02.2
    · have hc02T : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 →
          (c0 band ||| c2 band).toBitVec.getLsbD k.val = false := by
        intro k h0 h3 h6
        rw [UInt32.toBitVec_or, BitVec.getLsbD_or, hcTriad m0 hm0T k h0 h3 h6,
          hcTriad m2 hm2T k h0 h3 h6, Bool.false_or]
      obtain ⟨hlt9, hbit⟩ := expandTriads_bit_of_triadOnly _ band hc02T
        ⟨cellBitPos cell - 9, by omega⟩ hc1
      dsimp only at hlt9
      have hrib : (cell.val / 9) % 3 = 1 := by omega
      have hbEq : (((cellBitPos cell - 9) / 3) * 3) = ((cell.val % 9) / 3) * 3 := by
        have : cellBitPos cell - 9 = cell.val % 9 := by unfold cellBitPos at *; omega
        rw [this]
      rw [hbEq, UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hbit
      rcases hbit with hbit0 | hbit2
      · exact rowClaimBox_false puzzle solution state d cell hsol hfits hsolCell ⟨0, by omega⟩
          (by dsimp; omega) hbit0
      · exact rowClaimBox_false puzzle solution state d cell hsol hfits hsolCell ⟨2, by omega⟩
          (by dsimp; omega) hbit2
  · rw [shiftLeft18_getLsbD _ ⟨cellBitPos cell, by omega⟩] at h2
    obtain ⟨hge18, h2'⟩ := Bool.and_eq_true_iff.mp h2
    have hge18' : 18 ≤ cellBitPos cell := of_decide_eq_true hge18
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at h2'
    rcases h2' with hp2 | hc2
    · obtain ⟨hlt9, hbit⟩ := expandTriads_bit_of_triadOnly _ band (otherTriads_triadOnly _ band)
        ⟨cellBitPos cell - 18, by omega⟩ hp2
      have hrib : (cell.val / 9) % 3 = 2 := by omega
      have hbEq : (((cellBitPos cell - 18) / 3) * 3) = ((cell.val % 9) / 3) * 3 := by
        have : cellBitPos cell - 18 = cell.val % 9 := by unfold cellBitPos at *; omega
        rw [this]
      rw [hbEq] at hbit
      have ht2 : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 →
          (m2 band &&& (~~~(m0 band ||| m1 band))).toBitVec.getLsbD k.val = false := by
        intro k h0 h3 h6
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hm2T k h0 h3 h6, Bool.false_and]
      obtain ⟨b', hbne, htb'⟩ := otherTriads_exists_other _ band ht2 ⟨(cell.val % 9) / 3, by omega⟩ hbit
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
        UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_eq_true, Bool.and_eq_true] at htb'
      have hz01 : (m0 band).toBitVec.getLsbD (b'.val * 3) = false ∧
          (m1 band).toBitVec.getLsbD (b'.val * 3) = false := by
        have := htb'.2.2; simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this; exact this
      refine boxPointRow_false puzzle solution state d cell hsol hfits hsolCell b'
        (fun heq => hbne (by ext; exact heq)) (fun r hr => ?_)
      rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
      · simp only [hr0, ↓reduceIte]; exact hz01.1
      · simp only [hr1, Nat.one_ne_zero, ↓reduceIte]; exact hz01.2
      · omega
    · have hc01T : ∀ k : Fin 32, k.val ≠ 0 → k.val ≠ 3 → k.val ≠ 6 →
          (c0 band ||| c1 band).toBitVec.getLsbD k.val = false := by
        intro k h0 h3 h6
        rw [UInt32.toBitVec_or, BitVec.getLsbD_or, hcTriad m0 hm0T k h0 h3 h6,
          hcTriad m1 hm1T k h0 h3 h6, Bool.false_or]
      obtain ⟨hlt9, hbit⟩ := expandTriads_bit_of_triadOnly _ band hc01T
        ⟨cellBitPos cell - 18, by omega⟩ hc2
      have hrib : (cell.val / 9) % 3 = 2 := by omega
      have hbEq : (((cellBitPos cell - 18) / 3) * 3) = ((cell.val % 9) / 3) * 3 := by
        have : cellBitPos cell - 18 = cell.val % 9 := by unfold cellBitPos at *; omega
        rw [this]
      rw [hbEq, UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hbit
      rcases hbit with hbit0 | hbit1
      · exact rowClaimBox_false puzzle solution state d cell hsol hfits hsolCell ⟨0, by omega⟩
          (by dsimp; omega) hbit0
      · exact rowClaimBox_false puzzle solution state d cell hsol hfits hsolCell ⟨1, by omega⟩
          (by dsimp; omega) hbit1

private theorem bandOne_of_cell (candidates : BandVec) (cell : Fin 81)
    (h : hasCellBit candidates cell = true) :
    let r0 := candidates (cellBand cell) &&& rowBits
    let r1 := (candidates (cellBand cell) >>> 9) &&& rowBits
    let r2 := (candidates (cellBand cell) >>> 18) &&& rowBits
    (r0 ||| r1 ||| r2).toBitVec.getLsbD (cell.val % 9) = true := by
  dsimp only
  have hcol : cell.val % 9 < 9 := by omega
  have hpos : cellBitPos cell = ((cell.val / 9) % 3) * 9 + cell.val % 9 := by unfold cellBitPos; omega
  unfold hasCellBit at h; rw [hpos] at h
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and, BitVec.getLsbD_and,
    rowBits_getLsbD ⟨cell.val % 9, by omega⟩, hcol, decide_true, Bool.and_true,
    shiftRight9_getLsbD _ ⟨cell.val % 9, hcol⟩, shiftRight18_getLsbD _ ⟨cell.val % 9, hcol⟩,
    Bool.or_eq_true]
  rcases (show (cell.val / 9) % 3 = 0 ∨ (cell.val / 9) % 3 = 1 ∨ (cell.val / 9) % 3 = 2 by omega) with hm | hm | hm
  · left; left; rw [hm] at h; simpa using h
  · left; right; rw [hm] at h; simpa using h
  · right; rw [hm] at h; simpa using h

private theorem boxPointCol_false (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hsolCell : solution cell = UInt8.ofNat (d.val + 1))
    (otherBand : Fin 3) (hbne : otherBand.val ≠ cell.val / 27)
    (hbp :
      let bandOne : BandVec := fun b =>
        (state.candidates d b &&& rowBits) |||
        ((state.candidates d b >>> 9) &&& rowBits) |||
        ((state.candidates d b >>> 18) &&& rowBits)
      (keepSingleBit (fun b => bandOne b &&& boxCol0Bits) ⟨otherBand.val, by omega⟩ |||
       keepSingleBit (fun b => bandOne b &&& boxCol1Bits) ⟨otherBand.val, by omega⟩ |||
       keepSingleBit (fun b => bandOne b &&& boxCol2Bits) ⟨otherBand.val, by omega⟩).toBitVec.getLsbD
        (cell.val % 9) = true) :
    False := by
  let bandOne : BandVec := fun b =>
    (state.candidates d b &&& rowBits) |||
    ((state.candidates d b >>> 9) &&& rowBits) |||
    ((state.candidates d b >>> 18) &&& rowBits)
  let box : Fin 9 := ⟨otherBand.val * 3 + (cell.val % 9) / 3, by omega⟩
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
  have hsolBand : cellBand solCell = ⟨otherBand.val, by omega⟩ := by
    ext; dsimp [cellBand, solCell, boxIndex, box]; omega
  have hsolBoxCol : (solCell.val % 9) / 3 = (cell.val % 9) / 3 := by
    dsimp [solCell, boxIndex, box]; omega
  have hbo := bandOne_of_cell (state.candidates d) solCell hsolCand
  dsimp only at hbo
  rw [hsolBand] at hbo
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hbp
  have hsameCol : solCell.val % 9 = cell.val % 9 := by
    rcases hbp with (h0 | h1) | h2
    · obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ ⟨otherBand.val, by omega⟩
        ⟨cell.val % 9, by omega⟩ h0
      have hbit' := hbit
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, boxCol0Bits_getLsbD ⟨cell.val % 9, by omega⟩,
        Bool.and_eq_true, decide_eq_true_eq] at hbit'
      have hsolBit : (bandOne ⟨otherBand.val, by omega⟩ &&& boxCol0Bits).toBitVec.getLsbD
          (solCell.val % 9) = true := by
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, boxCol0Bits_getLsbD ⟨solCell.val % 9, by omega⟩,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hbo, by omega⟩
      have heq := keepSingleBit_unique _ huniq ⟨cell.val % 9, by omega⟩ ⟨solCell.val % 9, by omega⟩ hbit hsolBit
      exact (congrArg Fin.val heq).symm
    · obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ ⟨otherBand.val, by omega⟩
        ⟨cell.val % 9, by omega⟩ h1
      have hbit' := hbit
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, boxCol1Bits_getLsbD ⟨cell.val % 9, by omega⟩,
        Bool.and_eq_true, decide_eq_true_eq] at hbit'
      have hsolBit : (bandOne ⟨otherBand.val, by omega⟩ &&& boxCol1Bits).toBitVec.getLsbD
          (solCell.val % 9) = true := by
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, boxCol1Bits_getLsbD ⟨solCell.val % 9, by omega⟩,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hbo, by omega, by omega⟩
      have heq := keepSingleBit_unique _ huniq ⟨cell.val % 9, by omega⟩ ⟨solCell.val % 9, by omega⟩ hbit hsolBit
      exact (congrArg Fin.val heq).symm
    · obtain ⟨huniq, hbit⟩ := keepSingleBit_eq_true _ ⟨otherBand.val, by omega⟩
        ⟨cell.val % 9, by omega⟩ h2
      have hbit' := hbit
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, boxCol2Bits_getLsbD ⟨cell.val % 9, by omega⟩,
        Bool.and_eq_true, decide_eq_true_eq] at hbit'
      have hsolBit : (bandOne ⟨otherBand.val, by omega⟩ &&& boxCol2Bits).toBitVec.getLsbD
          (solCell.val % 9) = true := by
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, boxCol2Bits_getLsbD ⟨solCell.val % 9, by omega⟩,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hbo, by omega, by omega⟩
      have heq := keepSingleBit_unique _ huniq ⟨cell.val % 9, by omega⟩ ⟨solCell.val % 9, by omega⟩ hbit hsolBit
      exact (congrArg Fin.val heq).symm
  have hpeer : isPeer cell solCell = true := by
    unfold isPeer
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨fun heq => by
      have hcbEq := congrArg cellBand heq
      rw [hsolBand] at hcbEq
      have hval := congrArg Fin.val hcbEq
      dsimp [cellBand] at hval; omega,
      Or.inl (Or.inr hsameCol.symm)⟩
  exact validSolution_peers_ne puzzle solution hsol cell solCell hpeer (by rw [hsolCell, hk])

private theorem colClaimBox_false (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hsolCell : solution cell = UInt8.ofNat (d.val + 1))
    (c' : Fin 9) (hchute : c'.val / 3 = (cell.val % 9) / 3) (hcne : c'.val ≠ cell.val % 9)
    (hzero : ∀ b : Fin 3, b.val ≠ cell.val / 27 →
      ((state.candidates d ⟨b.val, by omega⟩ &&& rowBits) |||
       ((state.candidates d ⟨b.val, by omega⟩ >>> 9) &&& rowBits) |||
       ((state.candidates d ⟨b.val, by omega⟩ >>> 18) &&& rowBits)).toBitVec.getLsbD c'.val = false) :
    False := by
  obtain ⟨hc, _, hall⟩ := hsol.2.1 c'
  have hcNat : (UInt8.ofNat c'.val).toNat = c'.val := by rw [UInt8.toNat_ofNat']; omega
  have hcEq : (⟨(UInt8.ofNat c'.val).toNat, hc⟩ : Fin 9) = c' := by ext; exact hcNat
  rw [hcEq] at hall
  obtain ⟨row, hrow⟩ := hall d
  let solCell := columnIndex c' row
  obtain ⟨hsolRng, hsolCand⟩ := hfits solCell
  have hsolDigit : (⟨(solution solCell).toNat - 1, by omega⟩ : Fin 9) = d := by
    ext; dsimp only; rw [hrow, UInt8.toNat_ofNat']; omega
  rw [hsolDigit] at hsolCand
  have hsolCol : solCell.val % 9 = c'.val := by dsimp [solCell, columnIndex]; omega
  have hbo := bandOne_of_cell (state.candidates d) solCell hsolCand
  dsimp only at hbo
  rw [hsolCol] at hbo
  have hsameBand : solCell.val / 27 = cell.val / 27 := by
    by_cases hsame : solCell.val / 27 = cell.val / 27
    · exact hsame
    · have hz := hzero ⟨solCell.val / 27, by omega⟩ hsame
      have hcb : cellBand solCell = ⟨solCell.val / 27, by omega⟩ := rfl
      rw [hcb] at hbo; rw [hz] at hbo; cases hbo
  have hpeer : isPeer cell solCell = true := by
    unfold isPeer
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨fun heq => by subst heq; exact hcne hsolCol.symm, Or.inr ⟨hsameBand.symm, ?_⟩⟩
    rw [hsolCol, hchute]
  exact validSolution_peers_ne puzzle solution hsol cell solCell hpeer (by rw [hsolCell, hrow])

private theorem colClearOf_false (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hsolCell : solution cell = UInt8.ofNat (d.val + 1)) :
    hasCellBit (colClearOf (state.candidates d)) cell = false := by
  rw [Bool.eq_false_iff]
  intro hclear
  unfold hasCellBit colClearOf at hclear
  let bandOne : BandVec := fun b =>
    (state.candidates d b &&& rowBits) |||
    ((state.candidates d b >>> 9) &&& rowBits) |||
    ((state.candidates d b >>> 18) &&& rowBits)
  let o0 := bandOne ⟨0, by omega⟩
  let o1 := bandOne ⟨1, by omega⟩
  let o2 := bandOne ⟨2, by omega⟩
  let boxColPoint : BandVec := fun b =>
    keepSingleBit (fun x => bandOne x &&& boxCol0Bits) b |||
    keepSingleBit (fun x => bandOne x &&& boxCol1Bits) b |||
    keepSingleBit (fun x => bandOne x &&& boxCol2Bits) b
  let bp0 := boxColPoint ⟨0, by omega⟩
  let bp1 := boxColPoint ⟨1, by omega⟩
  let bp2 := boxColPoint ⟨2, by omega⟩
  let cc0 := otherColsInBox (o0 &&& (~~~(o1 ||| o2)))
  let cc1 := otherColsInBox (o1 &&& (~~~(o0 ||| o2)))
  let cc2 := otherColsInBox (o2 &&& (~~~(o0 ||| o1)))
  let colRowClear : BandVec := fun b =>
    if b.val = 0 then bp1 ||| bp2 ||| cc0
    else if b.val = 1 then bp0 ||| bp2 ||| cc1
    else if b.val = 2 then bp0 ||| bp1 ||| cc2
    else 0
  have hbp_ge9 : ∀ (b : Fin 4) (k : Fin 27), 9 ≤ k.val →
      (boxColPoint b).toBitVec.getLsbD k.val = false := by
    intro b k hk
    have hks : ∀ (mask : UInt32), mask.toBitVec.getLsbD k.val = false →
        (keepSingleBit (fun x => bandOne x &&& mask) b).toBitVec.getLsbD k.val = false := by
      intro mask hm
      unfold keepSingleBit; dsimp only
      split
      · rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hm, Bool.and_false]
      · simp
    simp only [boxColPoint, UInt32.toBitVec_or, BitVec.getLsbD_or]
    rw [hks boxCol0Bits (by rw [boxCol0Bits_getLsbD ⟨k.val, by omega⟩]; simp; omega),
      hks boxCol1Bits (by rw [boxCol1Bits_getLsbD ⟨k.val, by omega⟩]; simp; omega),
      hks boxCol2Bits (by rw [boxCol2Bits_getLsbD ⟨k.val, by omega⟩]; simp; omega)]
    rfl
  have hcrc_ge9 : ∀ (b : Fin 4) (k : Fin 27), 9 ≤ k.val →
      (colRowClear b).toBitVec.getLsbD k.val = false := by
    intro b k hk
    dsimp only [colRowClear]
    split
    · rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_or, BitVec.getLsbD_or,
        hbp_ge9 _ k hk, hbp_ge9 _ k hk, otherColsInBox_ge9 _ k hk]; rfl
    · split
      · rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_or, BitVec.getLsbD_or,
          hbp_ge9 _ k hk, hbp_ge9 _ k hk, otherColsInBox_ge9 _ k hk]; rfl
      · split
        · rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_or, BitVec.getLsbD_or,
            hbp_ge9 _ k hk, hbp_ge9 _ k hk, otherColsInBox_ge9 _ k hk]; rfl
        · simp
  change (colRowClear (cellBand cell) ||| (colRowClear (cellBand cell) <<< 9) |||
    (colRowClear (cellBand cell) <<< 18)).toBitVec.getLsbD (cellBitPos cell) = true at hclear
  have hcrc : (colRowClear (cellBand cell)).toBitVec.getLsbD (cell.val % 9) = true := by
    have hposLt : cellBitPos cell < 27 := by unfold cellBitPos; omega
    have hcolEq : cell.val % 9 = cellBitPos cell % 9 := by unfold cellBitPos; omega
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hclear
    rcases hclear with (h0 | h1) | h2
    · by_cases hlt9 : cellBitPos cell < 9
      · have : cell.val % 9 = cellBitPos cell := by omega
        rw [this]; exact h0
      · rw [hcrc_ge9 _ ⟨cellBitPos cell, by omega⟩ (by dsimp; omega)] at h0; cases h0
    · rw [shiftLeft9_getLsbD _ ⟨cellBitPos cell, by omega⟩] at h1
      obtain ⟨hge9, h1'⟩ := Bool.and_eq_true_iff.mp h1
      have hge9' : 9 ≤ cellBitPos cell := of_decide_eq_true hge9
      by_cases hlt18 : cellBitPos cell < 18
      · have : cell.val % 9 = cellBitPos cell - 9 := by omega
        rw [this]; exact h1'
      · rw [hcrc_ge9 _ ⟨cellBitPos cell - 9, by omega⟩ (by dsimp; omega)] at h1'; cases h1'
    · rw [shiftLeft18_getLsbD _ ⟨cellBitPos cell, by omega⟩] at h2
      obtain ⟨hge18, h2'⟩ := Bool.and_eq_true_iff.mp h2
      have hge18' : 18 ≤ cellBitPos cell := of_decide_eq_true hge18
      have : cell.val % 9 = cellBitPos cell - 18 := by omega
      rw [this]; exact h2'
  rcases (show cell.val / 27 = 0 ∨ cell.val / 27 = 1 ∨ cell.val / 27 = 2 by omega) with hb | hb | hb
  · have hcb : (cellBand cell).val = 0 := hb
    simp only [colRowClear, hcb, ↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hcrc
    rcases hcrc with (hbp1 | hbp2) | hcc0
    · exact boxPointCol_false puzzle solution state d cell hsol hfits hsolCell ⟨1, by omega⟩ (by dsimp; omega) hbp1
    · exact boxPointCol_false puzzle solution state d cell hsol hfits hsolCell ⟨2, by omega⟩ (by dsimp; omega) hbp2
    · obtain ⟨c', hchute, hcne, hc'⟩ := otherColsInBox_exists_other _ ⟨cell.val % 9, by omega⟩ hcc0
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
        UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_eq_true] at hc'
      have hz12 : o1.toBitVec.getLsbD c'.val = false ∧ o2.toBitVec.getLsbD c'.val = false := by
        have := hc'.2.2; simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this; exact this
      refine colClaimBox_false puzzle solution state d cell hsol hfits hsolCell c' hchute
        (fun heq => hcne (by ext; exact heq)) (fun b hbn => ?_)
      rcases (show b.val = 0 ∨ b.val = 1 ∨ b.val = 2 by omega) with hb0 | hb1 | hb2
      · omega
      · have : (⟨b.val, by omega⟩ : Fin 4) = ⟨1, by omega⟩ := by ext; exact hb1
        rw [this]; exact hz12.1
      · have : (⟨b.val, by omega⟩ : Fin 4) = ⟨2, by omega⟩ := by ext; exact hb2
        rw [this]; exact hz12.2
  · have hcb : (cellBand cell).val = 1 := hb
    simp only [colRowClear, hcb, Nat.one_ne_zero, ↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or,
      Bool.or_eq_true] at hcrc
    rcases hcrc with (hbp0 | hbp2) | hcc1
    · exact boxPointCol_false puzzle solution state d cell hsol hfits hsolCell ⟨0, by omega⟩ (by dsimp; omega) hbp0
    · exact boxPointCol_false puzzle solution state d cell hsol hfits hsolCell ⟨2, by omega⟩ (by dsimp; omega) hbp2
    · obtain ⟨c', hchute, hcne, hc'⟩ := otherColsInBox_exists_other _ ⟨cell.val % 9, by omega⟩ hcc1
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
        UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_eq_true] at hc'
      have hz02 : o0.toBitVec.getLsbD c'.val = false ∧ o2.toBitVec.getLsbD c'.val = false := by
        have := hc'.2.2; simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this; exact this
      refine colClaimBox_false puzzle solution state d cell hsol hfits hsolCell c' hchute
        (fun heq => hcne (by ext; exact heq)) (fun b hbn => ?_)
      rcases (show b.val = 0 ∨ b.val = 1 ∨ b.val = 2 by omega) with hb0 | hb1 | hb2
      · have : (⟨b.val, by omega⟩ : Fin 4) = ⟨0, by omega⟩ := by ext; exact hb0
        rw [this]; exact hz02.1
      · omega
      · have : (⟨b.val, by omega⟩ : Fin 4) = ⟨2, by omega⟩ := by ext; exact hb2
        rw [this]; exact hz02.2
  · have hcb : (cellBand cell).val = 2 := hb
    dsimp only [colRowClear] at hcrc
    rw [hcb] at hcrc
    simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
      UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true] at hcrc
    rcases hcrc with (hbp0 | hbp1) | hcc2
    · exact boxPointCol_false puzzle solution state d cell hsol hfits hsolCell ⟨0, by omega⟩ (by dsimp; omega) hbp0
    · exact boxPointCol_false puzzle solution state d cell hsol hfits hsolCell ⟨1, by omega⟩ (by dsimp; omega) hbp1
    · obtain ⟨c', hchute, hcne, hc'⟩ := otherColsInBox_exists_other _ ⟨cell.val % 9, by omega⟩ hcc2
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
        UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.and_eq_true] at hc'
      have hz01 : o0.toBitVec.getLsbD c'.val = false ∧ o1.toBitVec.getLsbD c'.val = false := by
        have := hc'.2.2; simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this; exact this
      refine colClaimBox_false puzzle solution state d cell hsol hfits hsolCell c' hchute
        (fun heq => hcne (by ext; exact heq)) (fun b hbn => ?_)
      rcases (show b.val = 0 ∨ b.val = 1 ∨ b.val = 2 by omega) with hb0 | hb1 | hb2
      · have : (⟨b.val, by omega⟩ : Fin 4) = ⟨0, by omega⟩ := by ext; exact hb0
        rw [this]; exact hz01.1
      · have : (⟨b.val, by omega⟩ : Fin 4) = ⟨1, by omega⟩ := by ext; exact hb1
        rw [this]; exact hz01.2
      · omega

theorem reduceBoxLineForDigit_preserves (puzzle solution : Grid) (state : State) (d : Fin 9)
    (cell : Fin 81) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state)
    (hsolCell : solution cell = UInt8.ofNat (d.val + 1)) :
    hasCellBit (reduceBoxLineForDigit (state.candidates d)) cell = true := by
  obtain ⟨hdigit, hcand⟩ := hfits cell
  have hdEq : (⟨(solution cell).toNat - 1, by omega⟩ : Fin 9) = d := by
    ext; dsimp only; rw [hsolCell, UInt8.toNat_ofNat']; omega
  rw [hdEq] at hcand
  have hrc := rowClearOf_false puzzle solution state d cell hsol hfits hsolCell
  have hcc := colClearOf_false puzzle solution state d cell hsol hfits hsolCell
  unfold reduceBoxLineForDigit hasCellBit bandVecAnd bandVecNot bandVecOr
  have hlt32 : cellBitPos cell < 32 := by unfold cellBitPos; omega
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
    UInt32.toBitVec_or, BitVec.getLsbD_or, decide_eq_true hlt32, Bool.true_and]
  unfold hasCellBit at hcand hrc hcc
  simp [hcand, hrc, hcc]

theorem applyBoxLineDigit_preserves (puzzle solution : Grid) (acc : Bool × State)
    (d : Fin 9) (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution acc.2) :
    SolutionFitsState solution (applyBoxLineDigit acc (UInt8.ofNat (d.val + 1))).2 := by
  unfold applyBoxLineDigit
  have hdNat : (UInt8.ofNat (d.val + 1)).toNat = d.val + 1 := by rw [UInt8.toNat_ofNat']; omega
  have hdigit : 1 ≤ (UInt8.ofNat (d.val + 1)).toNat ∧ (UInt8.ofNat (d.val + 1)).toNat ≤ 9 := by omega
  have hdEq : (⟨(UInt8.ofNat (d.val + 1)).toNat - 1, by omega⟩ : Fin 9) = d := by
    ext; dsimp only; omega
  simp only [dite_eq_left hdigit, hdEq]
  intro cell
  obtain ⟨hrng, hcand⟩ := hfits cell
  refine ⟨hrng, ?_⟩
  by_cases hsame : (⟨(solution cell).toNat - 1, by omega⟩ : Fin 9) = d
  · simp only [hsame, ↓reduceIte]
    have hsolCell : solution cell = UInt8.ofNat (d.val + 1) := by
      apply uint8_eq_of_toNat
      have := congrArg Fin.val hsame; dsimp only at this
      rw [UInt8.toNat_ofNat']; omega
    exact reduceBoxLineForDigit_preserves puzzle solution acc.2 d cell hsol hfits hsolCell
  · simp only [hsame, ↓reduceIte]
    exact hcand

theorem stepBoxLine_preserves (puzzle solution : Grid) (state : State)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    let res := stepBoxLine state
    res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2 := by
  dsimp only
  unfold stepBoxLine
  have hnoContra := hasContradiction_false_of_fits solution state hfits
  simp only [hnoContra, Bool.false_eq_true, ↓reduceIte]
  have hfold : ∀ (ds : List (Fin 9)) (acc : Bool × State),
      SolutionFitsState solution acc.2 →
      SolutionFitsState solution
        (ds.foldl (fun a d => applyBoxLineDigit a (UInt8.ofNat (d.val + 1))) acc).2 := by
    intro ds
    induction ds with
    | nil => intro acc hf; exact hf
    | cons d rest ih =>
      intro acc hf
      rw [List.foldl_cons]
      exact ih _ (applyBoxLineDigit_preserves puzzle solution acc d hsol hf)
  have hnextFits := hfold (List.finRange 9) (false, state) hfits
  have hnoContraNext := hasContradiction_false_of_fits solution _ hnextFits
  split
  · exact ⟨(fun h => by cases h), hnextFits⟩
  · simp only [hnoContraNext, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(fun h => by cases h), hnextFits⟩

end Qedoku
