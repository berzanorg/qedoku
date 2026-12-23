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

def matchesClue (clue digit : UInt8) : Bool :=
  (clue == 0) || (digit == clue)

def matchesPuzzleRow (puzzle solution : Grid) (row : UInt8) : Bool :=
  if h : row.toNat < 9 then
    let rowFin : Fin 9 := ⟨row.toNat, h⟩
    (List.finRange 9).all (fun column =>
      matchesClue (puzzle (rowIndex rowFin column)) (solution (rowIndex rowFin column)))
  else
    false

def isValidSolution (puzzle solution : Grid) : Bool :=
  (List.finRange 9).all (fun unit =>
    let unitByte : UInt8 := UInt8.ofNat unit.val
    isValidRow solution unitByte &&
    isValidColumn solution unitByte &&
    isValidBox solution unitByte &&
    matchesPuzzleRow puzzle solution unitByte)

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

def MatchesClue (clue digit : UInt8) : Prop :=
  clue = 0 ∨ digit = clue

def MatchesPuzzleRow (puzzle solution : Grid) (row : UInt8) : Prop :=
  ∃ h : row.toNat < 9,
    let rowFin : Fin 9 := ⟨row.toNat, h⟩
    ∀ column : Fin 9,
      MatchesClue (puzzle (rowIndex rowFin column)) (solution (rowIndex rowFin column))

def MatchesPuzzle (puzzle solution : Grid) : Prop :=
  ∀ cell : Fin 81, MatchesClue (puzzle cell) (solution cell)

def ValidSolution (puzzle solution : Grid) : Prop :=
  (∀ row : Fin 9, ValidRow solution (UInt8.ofNat row.val)) ∧
  (∀ column : Fin 9, ValidColumn solution (UInt8.ofNat column.val)) ∧
  (∀ box : Fin 9, ValidBox solution (UInt8.ofNat box.val)) ∧
  MatchesPuzzle puzzle solution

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

theorem matchesPuzzleRow_iff_matchesPuzzleRow (puzzle solution : Grid) (row : UInt8) :
    matchesPuzzleRow puzzle solution row = true ↔ MatchesPuzzleRow puzzle solution row := by
  unfold matchesPuzzleRow MatchesPuzzleRow
  by_cases h : row.toNat < 9
  · simp only [dite_eq_left h, List.all_eq_true, List.mem_finRange, true_implies,
      matchesClue, MatchesClue, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun hcols => ⟨h, hcols⟩, fun ⟨_, hcols⟩ => hcols⟩
  · simp [h]

private theorem matchesAllRows_iff_matchesPuzzle (puzzle solution : Grid) :
    (∀ row : Fin 9, MatchesPuzzleRow puzzle solution (UInt8.ofNat row.val)) ↔
      MatchesPuzzle puzzle solution := by
  constructor
  · intro hrows cell
    have hrow := hrows ⟨cell.val / 9, by omega⟩
    obtain ⟨h, hcols⟩ := hrow
    have htoNat : (UInt8.ofNat (cell.val / 9)).toNat = cell.val / 9 := by
      rw [UInt8.toNat_ofNat']; omega
    have hcell : rowIndex ⟨(UInt8.ofNat (cell.val / 9)).toNat, h⟩ ⟨cell.val % 9, by omega⟩ = cell := by
      ext; simp [rowIndex, htoNat]; omega
    rw [← hcell]
    exact hcols ⟨cell.val % 9, by omega⟩
  · intro hall row
    have h : (UInt8.ofNat row.val).toNat < 9 := by
      rw [UInt8.toNat_ofNat']; omega
    exact ⟨h, fun column => hall (rowIndex ⟨(UInt8.ofNat row.val).toNat, h⟩ column)⟩

theorem isValidSolution_iff_validSolution (puzzle solution : Grid) :
    isValidSolution puzzle solution = true ↔ ValidSolution puzzle solution := by
  unfold isValidSolution ValidSolution
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    isValidRow_iff_validRow, isValidColumn_iff_validColumn, isValidBox_iff_validBox,
    matchesPuzzleRow_iff_matchesPuzzleRow]
  constructor
  · intro hall
    refine ⟨fun r => (hall r).1.1.1, fun c => (hall c).1.1.2, fun b => (hall b).1.2, ?_⟩
    exact (matchesAllRows_iff_matchesPuzzle puzzle solution).mp (fun r => (hall r).2)
  · rintro ⟨hrows, hcols, hboxes, hmatch⟩ unit
    have hrowMatch := (matchesAllRows_iff_matchesPuzzle puzzle solution).mpr hmatch unit
    exact ⟨⟨⟨hrows unit, hcols unit⟩, hboxes unit⟩, hrowMatch⟩

abbrev BandVec := Fin 4 → UInt32

structure State where
  candidates : Fin 9 → BandVec
  assigned : BandVec

def allBandCells : UInt32 := 0x07ffffff

def allCellsMask : BandVec :=
  fun band => if band.val < 3 then allBandCells else 0

def zeroBandVec : BandVec :=
  fun _ => 0

def initialState : State :=
  { candidates := fun _ => allCellsMask, assigned := zeroBandVec }

def cellBand (cell : Fin 81) : Fin 4 :=
  ⟨cell.val / 27, by omega⟩

def cellBitPos (cell : Fin 81) : Nat :=
  cell.val % 27

def cellMask (cell : Fin 81) : BandVec :=
  fun band =>
    if band = cellBand cell then
      (1 : UInt32) <<< UInt32.ofNat (cellBitPos cell)
    else
      0

def isPeer (a b : Fin 81) : Bool :=
  (a != b) &&
  ((a.val / 9 == b.val / 9) ||
   (a.val % 9 == b.val % 9) ||
   ((a.val / 27 == b.val / 27) && ((a.val % 9) / 3 == (b.val % 9) / 3)))

def peerClearMask (cell : Fin 81) : BandVec :=
  fun band =>
    ~~~((List.finRange 81).foldl
      (fun acc other => if isPeer cell other then acc ||| cellMask other band else acc)
      0)

def bandVecAnd (a b : BandVec) : BandVec :=
  fun band => a band &&& b band

def bandVecOr (a b : BandVec) : BandVec :=
  fun band => a band ||| b band

def bandVecNot (a : BandVec) : BandVec :=
  fun band => ~~~(a band)

def vecNonZero (v : BandVec) : Bool :=
  (v ⟨0, by omega⟩ ||| v ⟨1, by omega⟩ ||| v ⟨2, by omega⟩) != 0

def assignCell (state : State) (cell digit : UInt8) : Bool × State :=
  if hcell : cell.toNat < 81 then
    if hdigit : 1 ≤ digit.toNat ∧ digit.toNat ≤ 9 then
      let cellFin : Fin 81 := ⟨cell.toNat, hcell⟩
      let digitFin : Fin 9 := ⟨digit.toNat - 1, by omega⟩
      let mask := cellMask cellFin
      if vecNonZero (bandVecAnd (state.candidates digitFin) mask) then
        let clearMask := bandVecNot mask
        let peers := peerClearMask cellFin
        let updatedCandidates : Fin 9 → BandVec := fun d =>
          if d = digitFin then
            bandVecOr (bandVecAnd (bandVecAnd (state.candidates d) clearMask) peers) mask
          else
            bandVecAnd (state.candidates d) clearMask
        (true, { candidates := updatedCandidates, assigned := bandVecOr state.assigned mask })
      else
        (false, state)
    else
      (false, state)
  else
    (false, state)

def initStep (acc : Bool × State) (cell : Fin 81) (clue : UInt8) : Bool × State :=
  if !acc.1 then
    acc
  else if clue == 0 then
    acc
  else
    assignCell acc.2 (UInt8.ofNat cell.val) clue

def initState (puzzle : Grid) : Bool × State :=
  (List.finRange 81).foldl (fun acc cell => initStep acc cell (puzzle cell)) (true, initialState)

def hasCellBit (v : BandVec) (cell : Fin 81) : Bool :=
  (v (cellBand cell)).toBitVec.getLsbD (cellBitPos cell)

def SolutionFitsState (solution : Grid) (state : State) : Prop :=
  ∀ cell : Fin 81,
    ∃ h : 1 ≤ (solution cell).toNat ∧ (solution cell).toNat ≤ 9,
      hasCellBit (state.candidates ⟨(solution cell).toNat - 1, by omega⟩) cell = true

private theorem allBandCells_getLsbD (bit : Fin 27) :
    allBandCells.toBitVec.getLsbD bit.val = true := by
  revert bit; decide

private theorem shiftOne32_getLsbD (pos bit : Fin 27) :
    ((1 : UInt32) <<< UInt32.ofNat pos.val).toBitVec.getLsbD bit.val = decide (bit = pos) := by
  revert pos bit; decide

private theorem cellMask_hasCellBit (a b : Fin 81) :
    hasCellBit (cellMask a) b = decide (a = b) := by
  unfold hasCellBit cellMask
  by_cases hband : cellBand b = cellBand a
  · simp only [hband, ↓reduceIte]
    rw [shiftOne32_getLsbD ⟨cellBitPos a, by unfold cellBitPos; omega⟩
      ⟨cellBitPos b, by unfold cellBitPos; omega⟩]
    by_cases hpos : cellBitPos b = cellBitPos a
    · have hab : a = b := by
        ext
        have hb : b.val / 27 = a.val / 27 := congrArg Fin.val hband
        unfold cellBitPos at hpos
        omega
      simp [hab, hpos]
    · have hab : a ≠ b := by
        intro h; subst h; exact hpos rfl
      simp [hab, hpos]
  · simp only [hband, ↓reduceIte]
    have hab : a ≠ b := by
      intro h; subst h; exact hband rfl
    simp [hab]

private theorem foldl_or_peer_getLsbD (xs : List (Fin 81)) (cell : Fin 81) (band : Fin 4)
    (acc : UInt32) (bit : Nat) :
    (xs.foldl (fun a other => if isPeer cell other then a ||| cellMask other band else a) acc).toBitVec.getLsbD bit =
      (acc.toBitVec.getLsbD bit ||
        xs.any (fun other => isPeer cell other && (cellMask other band).toBitVec.getLsbD bit)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases hp : isPeer cell x = true
    · simp only [hp, ↓reduceIte, List.any_cons, Bool.true_and, UInt32.toBitVec_or,
        BitVec.getLsbD_or, Bool.or_assoc]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_and, Bool.false_or]

private theorem peerClearMask_hasCellBit (a b : Fin 81) :
    hasCellBit (peerClearMask a) b = !isPeer a b := by
  unfold hasCellBit peerClearMask
  have hlt : cellBitPos b < 32 := by unfold cellBitPos; omega
  rw [UInt32.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hlt, Bool.true_and]
  rw [foldl_or_peer_getLsbD]
  have hzero : (0 : UInt32).toBitVec.getLsbD (cellBitPos b) = false := by simp
  rw [hzero, Bool.false_or]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro ⟨other, hp, hbit⟩
    have hcb : hasCellBit (cellMask other) b = true := hbit
    rw [cellMask_hasCellBit, decide_eq_true_eq] at hcb
    subst hcb
    exact hp
  · intro hp
    refine ⟨b, hp, ?_⟩
    change hasCellBit (cellMask b) b = true
    rw [cellMask_hasCellBit, decide_eq_true_eq]

private theorem vecNonZero_of_hasCellBit (v : BandVec) (cell : Fin 81)
    (h : hasCellBit v cell = true) :
    vecNonZero v = true := by
  unfold vecNonZero
  simp only [bne_iff_ne, ne_eq]
  intro hzero
  have hbit : (v ⟨0, by omega⟩ ||| v ⟨1, by omega⟩ ||| v ⟨2, by omega⟩).toBitVec.getLsbD
      (cellBitPos cell) = false := by
    rw [hzero]; simp
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_false_iff] at hbit
  unfold hasCellBit cellBand at h
  have hdiv : cell.val / 27 = 0 ∨ cell.val / 27 = 1 ∨ cell.val / 27 = 2 := by omega
  rcases hdiv with h0 | h1 | h2
  · have : (⟨cell.val / 27, by omega⟩ : Fin 4) = ⟨0, by omega⟩ := by ext; exact h0
    rw [this] at h; rw [hbit.1.1] at h; cases h
  · have : (⟨cell.val / 27, by omega⟩ : Fin 4) = ⟨1, by omega⟩ := by ext; exact h1
    rw [this] at h; rw [hbit.1.2] at h; cases h
  · have : (⟨cell.val / 27, by omega⟩ : Fin 4) = ⟨2, by omega⟩ := by ext; exact h2
    rw [this] at h; rw [hbit.2] at h; cases h

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => by simp
  | x :: xs, ys, hnd, hsub => by
    have hx_in : x ∈ ys := hsub x (by simp)
    have hx_notin : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_tail : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hsub_tail : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun heq => by subst heq; exact hx_notin hz)).mpr (hsub z (by simp [hz]))
    have hle := nodup_length_le_of_subset xs (ys.erase x) hnd_tail hsub_tail
    rw [List.length_erase_of_mem hx_in] at hle
    have hpos : 0 < ys.length := List.length_pos_of_mem hx_in
    simp; omega

private theorem unit_injective_of_hasAllDigits (f : Fin 9 → Fin 9)
    (hsurj : ∀ d : Fin 9, ∃ i : Fin 9, f i = d) :
    ∀ i j : Fin 9, f i = f j → i = j := by
  intro i j hij
  exact Classical.byContradiction fun hne => by
    let rest := (List.finRange 9).erase j
    have hrest_len : rest.length = 8 := by
      rw [List.length_erase_of_mem (List.mem_finRange j), List.length_finRange]
    have hcover : ∀ d ∈ List.finRange 9, d ∈ rest.map f := by
      intro d _
      obtain ⟨k, hk⟩ := hsurj d
      by_cases hkj : k = j
      · subst hkj
        refine List.mem_map.mpr ⟨i, ?_, by rw [hij, hk]⟩
        exact (List.mem_erase_of_ne hne).mpr (List.mem_finRange i)
      · refine List.mem_map.mpr ⟨k, ?_, hk⟩
        exact (List.mem_erase_of_ne hkj).mpr (List.mem_finRange k)
    have hge := nodup_length_le_of_subset (List.finRange 9) (rest.map f)
      (List.nodup_finRange 9) hcover
    simp [hrest_len] at hge

private theorem validUnit_cells_ne (solution : Grid) (unitIndex : Fin 9 → Fin 9 → Fin 81)
    (u : Fin 9) (hvalid : ValidUnit solution unitIndex (UInt8.ofNat u.val))
    (i j : Fin 9) (hne : i ≠ j) :
    solution (unitIndex u i) ≠ solution (unitIndex u j) := by
  obtain ⟨hu, hdigits, hall⟩ := hvalid
  have htoNat : (UInt8.ofNat u.val).toNat = u.val := by rw [UInt8.toNat_ofNat']; omega
  have huEq : (⟨(UInt8.ofNat u.val).toNat, hu⟩ : Fin 9) = u := by ext; exact htoNat
  rw [huEq] at hdigits hall
  let f : Fin 9 → Fin 9 := fun k => ⟨(solution (unitIndex u k)).toNat - 1, by
    have h1 : 1 ≤ (solution (unitIndex u k)).toNat := (hdigits k).1
    have h9 : (solution (unitIndex u k)).toNat ≤ 9 := (hdigits k).2
    omega⟩
  have hsurj : ∀ d : Fin 9, ∃ k : Fin 9, f k = d := by
    intro d
    obtain ⟨k, hk⟩ := hall d
    refine ⟨k, ?_⟩
    ext; dsimp [f]; rw [hk, UInt8.toNat_ofNat']; omega
  intro heq
  have hfeq : f i = f j := by ext; dsimp [f]; rw [heq]
  exact hne (unit_injective_of_hasAllDigits f hsurj i j hfeq)

private theorem validSolution_peers_ne (puzzle solution : Grid)
    (hsol : ValidSolution puzzle solution) (a b : Fin 81) (hpeer : isPeer a b = true) :
    solution a ≠ solution b := by
  obtain ⟨hrows, hcols, hboxes, _⟩ := hsol
  unfold isPeer at hpeer
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hpeer
  obtain ⟨hne, hsame⟩ := hpeer
  rcases hsame with (hrow | hcol) | ⟨hband, hboxcol⟩
  · let r : Fin 9 := ⟨a.val / 9, by omega⟩
    let ca : Fin 9 := ⟨a.val % 9, by omega⟩
    let cb : Fin 9 := ⟨b.val % 9, by omega⟩
    have ha : rowIndex r ca = a := by ext; simp [rowIndex, r, ca]; omega
    have hb : rowIndex r cb = b := by ext; simp [rowIndex, r, cb]; omega
    have hcab : ca ≠ cb := by intro h; apply hne; rw [← ha, ← hb, h]
    rw [← ha, ← hb]
    exact validUnit_cells_ne solution rowIndex r (hrows r) ca cb hcab
  · let c : Fin 9 := ⟨a.val % 9, by omega⟩
    let ra : Fin 9 := ⟨a.val / 9, by omega⟩
    let rb : Fin 9 := ⟨b.val / 9, by omega⟩
    have ha : columnIndex c ra = a := by ext; simp [columnIndex, c, ra]; omega
    have hb : columnIndex c rb = b := by ext; simp [columnIndex, c, rb]; omega
    have hrab : ra ≠ rb := by intro h; apply hne; rw [← ha, ← hb, h]
    rw [← ha, ← hb]
    exact validUnit_cells_ne solution columnIndex c (hcols c) ra rb hrab
  · let box : Fin 9 := ⟨(a.val / 27) * 3 + (a.val % 9) / 3, by omega⟩
    let ia : Fin 9 := ⟨((a.val / 9) % 3) * 3 + (a.val % 3), by omega⟩
    let ib : Fin 9 := ⟨((b.val / 9) % 3) * 3 + (b.val % 3), by omega⟩
    have ha : boxIndex box ia = a := by ext; simp [boxIndex, box, ia]; omega
    have hb : boxIndex box ib = b := by ext; simp [boxIndex, box, ib]; omega
    have hiab : ia ≠ ib := by intro h; apply hne; rw [← ha, ← hb, h]
    rw [← ha, ← hb]
    exact validUnit_cells_ne solution boxIndex box (hboxes box) ia ib hiab

private theorem validSolution_validDigit (puzzle solution : Grid)
    (hsol : ValidSolution puzzle solution) (cell : Fin 81) :
    1 ≤ (solution cell).toNat ∧ (solution cell).toNat ≤ 9 := by
  let r : Fin 9 := ⟨cell.val / 9, by omega⟩
  let c : Fin 9 := ⟨cell.val % 9, by omega⟩
  obtain ⟨hr, hdigits, _⟩ := hsol.1 r
  have htoNat : (UInt8.ofNat r.val).toNat = r.val := by rw [UInt8.toNat_ofNat']; omega
  have hrEq : (⟨(UInt8.ofNat r.val).toNat, hr⟩ : Fin 9) = r := by ext; exact htoNat
  rw [hrEq] at hdigits
  have hcell : rowIndex r c = cell := by ext; simp [rowIndex, r, c]; omega
  rw [← hcell]
  exact ⟨(hdigits c).1, (hdigits c).2⟩

theorem initialState_fits (puzzle solution : Grid) (hsol : ValidSolution puzzle solution) :
    SolutionFitsState solution initialState := by
  intro cell
  refine ⟨validSolution_validDigit puzzle solution hsol cell, ?_⟩
  unfold initialState hasCellBit allCellsMask cellBand
  have hlt : cell.val / 27 < 3 := by omega
  simp only [hlt, ↓reduceIte]
  exact allBandCells_getLsbD ⟨cellBitPos cell, by unfold cellBitPos; omega⟩

theorem assignCell_preserves (puzzle solution : Grid) (state : State) (cell : Fin 81)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    let res := assignCell state (UInt8.ofNat cell.val) (solution cell)
    res.1 = true ∧ SolutionFitsState solution res.2 := by
  have hcellNat : (UInt8.ofNat cell.val).toNat = cell.val := by rw [UInt8.toNat_ofNat']; omega
  have hcellLt : (UInt8.ofNat cell.val).toNat < 81 := by omega
  obtain ⟨hdigit, hcand⟩ := hfits cell
  have hcellEq : (⟨(UInt8.ofNat cell.val).toNat, hcellLt⟩ : Fin 81) = cell := by ext; exact hcellNat
  have hnonzero :
      vecNonZero (bandVecAnd (state.candidates ⟨(solution cell).toNat - 1, by omega⟩) (cellMask cell)) = true := by
    apply vecNonZero_of_hasCellBit _ cell
    unfold hasCellBit bandVecAnd
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    have h1 : hasCellBit (state.candidates ⟨(solution cell).toNat - 1, by omega⟩) cell = true := hcand
    have h2 : hasCellBit (cellMask cell) cell = true := by rw [cellMask_hasCellBit]; simp
    exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩
  dsimp only
  unfold assignCell
  simp only [dite_eq_left hcellLt, dite_eq_left hdigit, hcellEq, hnonzero, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  intro other
  obtain ⟨hotherDigit, hotherCand⟩ := hfits other
  refine ⟨hotherDigit, ?_⟩
  by_cases hsameDigit : (⟨(solution other).toNat - 1, by omega⟩ : Fin 9) =
      ⟨(solution cell).toNat - 1, by omega⟩
  · simp only [hsameDigit, ↓reduceIte]
    unfold hasCellBit bandVecOr bandVecAnd bandVecNot
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
    by_cases hsameCell : cell = other
    · subst hsameCell
      have hm : hasCellBit (cellMask cell) cell = true := by rw [cellMask_hasCellBit]; simp
      exact Bool.or_eq_true_iff.mpr (Or.inr hm)
    · apply Bool.or_eq_true_iff.mpr; left
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_and, BitVec.getLsbD_and]
      have hsolEq : solution cell = solution other := by
        apply uint8_eq_of_toNat
        have := congrArg Fin.val hsameDigit
        dsimp only at this
        omega
      have hnotPeer : isPeer cell other = false := by
        cases hpeer : isPeer cell other with
        | false => rfl
        | true => exact absurd hsolEq (validSolution_peers_ne puzzle solution hsol cell other hpeer)
      have h1 : hasCellBit (state.candidates ⟨(solution cell).toNat - 1, by omega⟩) other = true := by
        rw [← hsameDigit]; exact hotherCand
      have h2 : (~~~cellMask cell (cellBand other)).toBitVec.getLsbD (cellBitPos other) = true := by
        have hlt32 : cellBitPos other < 32 := by unfold cellBitPos; omega
        rw [UInt32.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hlt32, Bool.true_and]
        have hm : hasCellBit (cellMask cell) other = false := by
          rw [cellMask_hasCellBit]; simp [hsameCell]
        simp [hasCellBit] at hm
        simp [hm]
      have h3 : hasCellBit (peerClearMask cell) other = true := by
        rw [peerClearMask_hasCellBit, hnotPeer]; rfl
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, h2⟩, h3⟩
  · simp only [hsameDigit, ↓reduceIte]
    have hneCell : cell ≠ other := by
      intro heq; subst heq; exact hsameDigit rfl
    unfold hasCellBit bandVecAnd bandVecNot
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    have hlt32 : cellBitPos other < 32 := by unfold cellBitPos; omega
    have h2 : (~~~cellMask cell (cellBand other)).toBitVec.getLsbD (cellBitPos other) = true := by
      rw [UInt32.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hlt32, Bool.true_and]
      have hm : hasCellBit (cellMask cell) other = false := by
        rw [cellMask_hasCellBit]; simp [hneCell]
      simp [hasCellBit] at hm
      simp [hm]
    exact Bool.and_eq_true_iff.mpr ⟨hotherCand, h2⟩

theorem initState_complete (puzzle solution : Grid) (hsol : ValidSolution puzzle solution) :
    let res := initState puzzle
    res.1 = true ∧ SolutionFitsState solution res.2 := by
  unfold initState
  suffices h : ∀ (cells : List (Fin 81)) (acc : Bool × State),
      acc.1 = true → SolutionFitsState solution acc.2 →
      let res := cells.foldl (fun a cell => initStep a cell (puzzle cell)) acc
      res.1 = true ∧ SolutionFitsState solution res.2 by
    exact h (List.finRange 81) (true, initialState) rfl (initialState_fits puzzle solution hsol)
  intro cells
  induction cells with
  | nil => intro acc hok hfits; exact ⟨hok, hfits⟩
  | cons cell rest ih =>
    intro acc hok hfits
    rw [List.foldl_cons]
    unfold initStep
    simp only [hok, Bool.not_true]
    by_cases hclue : puzzle cell == 0
    · simp only [hclue, ↓reduceIte]
      exact ih acc hok hfits
    · simp only [hclue, Bool.false_eq_true, ↓reduceIte]
      have hclueNe : puzzle cell ≠ 0 := by simpa using hclue
      have hmatch : solution cell = puzzle cell := by
        rcases hsol.2.2.2 cell with h0 | heq
        · exact absurd h0 hclueNe
        · exact heq
      rw [← hmatch]
      have hnext := assignCell_preserves puzzle solution acc.2 cell hsol hfits
      exact ih _ hnext.1 hnext.2

def scanStep (acc : BandVec × BandVec × BandVec) (c : BandVec) : BandVec × BandVec × BandVec :=
  let (one, two, three) := acc
  (bandVecOr one c, bandVecOr two (bandVecAnd one c), bandVecOr three (bandVecAnd two c))

def candidateCounts (candidates : Fin 9 → BandVec) : BandVec × BandVec × BandVec :=
  (List.finRange 9).foldl (fun acc d => scanStep acc (candidates d))
    (zeroBandVec, zeroBandVec, zeroBandVec)

def hasContradiction (state : State) : Bool :=
  let (one, _, _) := candidateCounts state.candidates
  vecNonZero (bandVecAnd allCellsMask (bandVecNot one))

def scanNakedSingles (state : State) : BandVec :=
  let (one, two, _) := candidateCounts state.candidates
  bandVecAnd (bandVecAnd (bandVecAnd one (bandVecNot two)) (bandVecNot state.assigned)) allCellsMask

def scanBivalue (state : State) : BandVec :=
  let (_, two, three) := candidateCounts state.candidates
  bandVecAnd (bandVecAnd (bandVecAnd two (bandVecNot three)) (bandVecNot state.assigned)) allCellsMask

private theorem allBandCells_getLsbD_iff (bit : Fin 32) :
    allBandCells.toBitVec.getLsbD bit.val = decide (bit.val < 27) := by
  revert bit; decide

private theorem foldl_scanStep_one (ds : List (Fin 9)) (c : Fin 9 → BandVec)
    (one two three : BandVec) (cell : Fin 81) :
    hasCellBit (ds.foldl (fun acc d => scanStep acc (c d)) (one, two, three)).1 cell =
      (hasCellBit one cell || ds.any (fun d => hasCellBit (c d) cell)) := by
  induction ds generalizing one two three with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [scanStep, List.any_cons, hasCellBit, bandVecOr, UInt32.toBitVec_or, BitVec.getLsbD_or,
      Bool.or_assoc]

private theorem foldl_scanStep_two_mono (ds : List (Fin 9)) (c : Fin 9 → BandVec)
    (one two three : BandVec) (cell : Fin 81) (htwo : hasCellBit two cell = true) :
    hasCellBit (ds.foldl (fun acc d => scanStep acc (c d)) (one, two, three)).2.1 cell = true := by
  induction ds generalizing one two three with
  | nil => exact htwo
  | cons x xs ih =>
    rw [List.foldl_cons]
    unfold scanStep
    apply ih
    unfold hasCellBit bandVecOr
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
    exact Bool.or_eq_true_iff.mpr (Or.inl htwo)

private theorem foldl_scanStep_two_of_one (ds : List (Fin 9)) (c : Fin 9 → BandVec)
    (one two three : BandVec) (cell : Fin 81) (hone : hasCellBit one cell = true)
    (hmem : ∃ d ∈ ds, hasCellBit (c d) cell = true) :
    hasCellBit (ds.foldl (fun acc d => scanStep acc (c d)) (one, two, three)).2.1 cell = true := by
  induction ds generalizing one two three with
  | nil =>
    obtain ⟨d, hd, _⟩ := hmem
    cases hd
  | cons x xs ih =>
    rw [List.foldl_cons]
    unfold scanStep
    obtain ⟨d, hd, hcd⟩ := hmem
    rcases List.mem_cons.mp hd with rfl | hxs
    · apply foldl_scanStep_two_mono
      unfold hasCellBit bandVecOr bandVecAnd
      rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and, BitVec.getLsbD_and]
      exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hone, hcd⟩))
    · apply ih
      · unfold hasCellBit bandVecOr
        rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
        exact Bool.or_eq_true_iff.mpr (Or.inl hone)
      · exact ⟨d, hxs, hcd⟩

private theorem foldl_scanStep_two_of_distinct (ds : List (Fin 9)) (c : Fin 9 → BandVec)
    (one two three : BandVec) (cell : Fin 81) (hnd : ds.Nodup) {d1 d2 : Fin 9}
    (h1 : d1 ∈ ds) (h2 : d2 ∈ ds) (hne : d1 ≠ d2)
    (hc1 : hasCellBit (c d1) cell = true) (hc2 : hasCellBit (c d2) cell = true) :
    hasCellBit (ds.foldl (fun acc d => scanStep acc (c d)) (one, two, three)).2.1 cell = true := by
  induction ds generalizing one two three with
  | nil => cases h1
  | cons x xs ih =>
    rw [List.foldl_cons]
    unfold scanStep
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    rcases List.mem_cons.mp h1 with rfl | h1xs
    · have h2xs : d2 ∈ xs := by
        rcases List.mem_cons.mp h2 with rfl | h2xs
        · exact absurd rfl hne
        · exact h2xs
      apply foldl_scanStep_two_of_one
      · unfold hasCellBit bandVecOr
        rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
        exact Bool.or_eq_true_iff.mpr (Or.inr hc1)
      · exact ⟨d2, h2xs, hc2⟩
    · rcases List.mem_cons.mp h2 with rfl | h2xs
      · apply foldl_scanStep_two_of_one
        · unfold hasCellBit bandVecOr
          rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
          exact Bool.or_eq_true_iff.mpr (Or.inr hc2)
        · exact ⟨d1, h1xs, hc1⟩
      · exact ih _ _ _ hnd_xs h1xs h2xs

theorem hasContradiction_false_of_fits (solution : Grid) (state : State)
    (hfits : SolutionFitsState solution state) :
    hasContradiction state = false := by
  unfold hasContradiction candidateCounts
  simp only [vecNonZero, bne_eq_false_iff_eq]
  let res := (List.finRange 9).foldl (fun acc d => scanStep acc (state.candidates d))
    (zeroBandVec, zeroBandVec, zeroBandVec)
  have hbandZero : ∀ b : Fin 3,
      bandVecAnd allCellsMask (bandVecNot res.1) ⟨b.val, by omega⟩ = 0 := by
    intro b
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [bandVecAnd, allCellsMask, bandVecNot, UInt32.toBitVec_and, BitVec.getLsbD_and,
      UInt32.toBitVec_not, BitVec.getLsbD_not, UInt32.toBitVec_zero, BitVec.getLsbD_zero]
    have hbLt : b.val < 3 := b.isLt
    simp only [hbLt, ↓reduceIte]
    rw [allBandCells_getLsbD_iff ⟨k, hk⟩]
    by_cases hk27 : k < 27
    · simp only [hk27, decide_true, Bool.true_and, decide_eq_true hk]
      let cell : Fin 81 := ⟨b.val * 27 + k, by omega⟩
      obtain ⟨hdigit, hcand⟩ := hfits cell
      have hone : hasCellBit res.1 cell = true := by
        dsimp [res]
        rw [foldl_scanStep_one]
        apply Bool.or_eq_true_iff.mpr; right
        exact List.any_eq_true.mpr ⟨⟨(solution cell).toNat - 1, by omega⟩, List.mem_finRange _, hcand⟩
      have hcb : cellBand cell = ⟨b.val, by omega⟩ := by
        ext; dsimp [cellBand, cell]; omega
      have hbp : cellBitPos cell = k := by
        dsimp [cellBitPos, cell]; omega
      unfold hasCellBit at hone
      rw [hcb, hbp] at hone
      simp [hone]
    · simp [hk27]
  change bandVecAnd allCellsMask (bandVecNot res.1) ⟨0, by omega⟩ |||
    bandVecAnd allCellsMask (bandVecNot res.1) ⟨1, by omega⟩ |||
    bandVecAnd allCellsMask (bandVecNot res.1) ⟨2, by omega⟩ = 0
  rw [hbandZero ⟨0, by omega⟩, hbandZero ⟨1, by omega⟩, hbandZero ⟨2, by omega⟩]
  rfl

theorem scanNakedSingles_unique (solution : Grid) (state : State) (cell : Fin 81)
    (d : Fin 9) (hfits : SolutionFitsState solution state)
    (hnaked : hasCellBit (scanNakedSingles state) cell = true)
    (hcand : hasCellBit (state.candidates d) cell = true) :
    UInt8.ofNat (d.val + 1) = solution cell := by
  obtain ⟨hdigit, hsolCand⟩ := hfits cell
  let dSol : Fin 9 := ⟨(solution cell).toNat - 1, by omega⟩
  have htwoFalse : hasCellBit (candidateCounts state.candidates).2.1 cell = false := by
    unfold scanNakedSingles candidateCounts at hnaked
    dsimp only at hnaked
    unfold hasCellBit bandVecAnd bandVecNot at hnaked
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
      Bool.and_eq_true] at hnaked
    simpa [hasCellBit, candidateCounts] using hnaked.1.1.2.2
  have hdEq : d = dSol := by
    exact Classical.byContradiction fun hne => by
      have htwoTrue := foldl_scanStep_two_of_distinct (List.finRange 9) state.candidates
        zeroBandVec zeroBandVec zeroBandVec cell (List.nodup_finRange 9)
        (List.mem_finRange d) (List.mem_finRange dSol) hne hcand hsolCand
      unfold candidateCounts at htwoFalse
      rw [htwoTrue] at htwoFalse
      cases htwoFalse
  apply uint8_eq_of_toNat
  rw [UInt8.toNat_ofNat']
  have hval := congrArg Fin.val hdEq
  dsimp [dSol] at hval
  omega

def ctz27 (x : UInt32) : UInt8 :=
  (List.range 27).reverse.foldl
    (fun acc i => if ((x >>> UInt32.ofNat i) &&& 1) != 0 then UInt8.ofNat i else acc)
    27

def findFirstCell (mask : BandVec) : UInt8 :=
  let b0 := mask ⟨0, by omega⟩ &&& allBandCells
  let b1 := mask ⟨1, by omega⟩ &&& allBandCells
  let b2 := mask ⟨2, by omega⟩ &&& allBandCells
  if b0 != 0 then ctz27 b0
  else if b1 != 0 then 27 + ctz27 b1
  else if b2 != 0 then 54 + ctz27 b2
  else 81

def cellCandidates (state : State) (cell : UInt8) : UInt16 :=
  if h : cell.toNat < 81 then
    let cellFin : Fin 81 := ⟨cell.toNat, h⟩
    let band := cellBand cellFin
    let bitMask : UInt32 := (1 : UInt32) <<< UInt32.ofNat (cellBitPos cellFin)
    (List.finRange 9).foldl
      (fun acc d =>
        if (state.candidates d band &&& bitMask) != 0 then
          acc ||| ((1 : UInt16) <<< UInt16.ofNat d.val)
        else
          acc)
      0
  else
    0

def ctz16 (x : UInt16) : UInt8 :=
  (List.range 16).reverse.foldl
    (fun acc i => if ((x >>> UInt16.ofNat i) &&& 1) != 0 then UInt8.ofNat i else acc)
    16

inductive StepStatus where
  | progress
  | done
  | contradiction
  deriving DecidableEq

def stepNakedSingle (state : State) : StepStatus × State :=
  if hasContradiction state then
    (.contradiction, state)
  else
    let singles := scanNakedSingles state
    let cell := findFirstCell singles
    if cell == 81 then
      (.done, state)
    else
      let mask := cellCandidates state cell
      if mask == 0 then
        (.contradiction, state)
      else
        let digit := ctz16 mask + 1
        let (ok, nextState) := assignCell state cell digit
        if ok then (.progress, nextState) else (.contradiction, nextState)

private theorem one32_getLsbD (k : Fin 32) :
    (1 : UInt32).toBitVec.getLsbD k.val = decide (k.val = 0) := by
  revert k; decide

private theorem one16_getLsbD (k : Fin 16) :
    (1 : UInt16).toBitVec.getLsbD k.val = decide (k.val = 0) := by
  revert k; decide

private theorem shiftOne32_getLsbD_fin32 (pos : Fin 27) (bit : Fin 32) :
    ((1 : UInt32) <<< UInt32.ofNat pos.val).toBitVec.getLsbD bit.val = decide (bit.val = pos.val) := by
  revert pos bit; decide

private theorem bit32_test_eq_getLsbD (x : UInt32) (i : Fin 27) :
    (((x >>> UInt32.ofNat i.val) &&& 1) != 0) = x.toBitVec.getLsbD i.val := by
  have hi32 : i.val < 32 := by omega
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simp only [bne_iff_ne, ne_eq] at h
    have h0 : ((x >>> UInt32.ofNat i.val) &&& 1).toBitVec.getLsbD 0 = true := by
      cases hb : ((x >>> UInt32.ofNat i.val) &&& 1).toBitVec.getLsbD 0 with
      | true => rfl
      | false =>
        exfalso; apply h
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_zero, BitVec.getLsbD_zero]
        by_cases hk0 : k = 0
        · subst hk0; simpa [UInt32.toBitVec_and, BitVec.getLsbD_and] using hb
        · rw [one32_getLsbD ⟨k, hk⟩]; simp [hk0]
    simp [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt hi32] at h0
    exact h0
  · intro h
    simp only [bne_iff_ne, ne_eq]
    intro hzero
    have h0 : ((x >>> UInt32.ofNat i.val) &&& 1).toBitVec.getLsbD 0 = false := by
      rw [hzero]; simp
    simp [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt hi32, h] at h0

private theorem ctz27_spec (x : UInt32) (hx : x &&& allBandCells ≠ 0) :
    let pos := ctz27 (x &&& allBandCells)
    pos.toNat < 27 ∧ x.toBitVec.getLsbD pos.toNat = true := by
  let y := x &&& allBandCells
  have hy : ∃ i ∈ (List.range 27).reverse, ((y >>> UInt32.ofNat i) &&& 1) != 0 := by
    apply Classical.byContradiction
    intro hnone
    apply hx
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [UInt32.toBitVec_zero, BitVec.getLsbD_zero]
    by_cases hk27 : k < 27
    · have hmem : k ∈ (List.range 27).reverse := List.mem_reverse.mpr (List.mem_range.mpr hk27)
      have hfalse : (((y >>> UInt32.ofNat k) &&& 1) != 0) = false := by
        cases hc : (((y >>> UInt32.ofNat k) &&& 1) != 0) with
        | false => rfl
        | true => exact absurd ⟨k, hmem, hc⟩ hnone
      rw [bit32_test_eq_getLsbD y ⟨k, hk27⟩] at hfalse
      exact hfalse
    · simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, allBandCells_getLsbD_iff ⟨k, hk⟩,
        hk27, decide_false, Bool.and_false]
  suffices hfold : ∀ (is : List Nat) (acc : UInt8),
      (∀ i ∈ is, i < 27) →
      ((acc.toNat < 27 ∧ y.toBitVec.getLsbD acc.toNat = true) ∨
        ∃ i ∈ is, ((y >>> UInt32.ofNat i) &&& 1) != 0) →
      let r := is.foldl
        (fun a i => if ((y >>> UInt32.ofNat i) &&& 1) != 0 then UInt8.ofNat i else a) acc
      r.toNat < 27 ∧ y.toBitVec.getLsbD r.toNat = true by
    have hres := hfold (List.range 27).reverse 27
      (fun i hi => List.mem_range.mp (List.mem_reverse.mp hi)) (Or.inr hy)
    refine ⟨hres.1, ?_⟩
    have hbit := hres.2
    simp only [y, UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hbit
    exact hbit.1
  intro is
  induction is with
  | nil =>
    intro acc _ hcond
    rcases hcond with hacc | ⟨i, hi, _⟩
    · exact hacc
    · cases hi
  | cons i rest ih =>
    intro acc hlt hcond
    rw [List.foldl_cons]
    have hiLt : i < 27 := hlt i (by simp)
    have hrestLt : ∀ j ∈ rest, j < 27 := fun j hj => hlt j (by simp [hj])
    by_cases htest : (((y >>> UInt32.ofNat i) &&& 1) != 0) = true
    · simp only [htest, ↓reduceIte]
      apply ih _ hrestLt; left
      have htoNat : (UInt8.ofNat i).toNat = i := by rw [UInt8.toNat_ofNat']; omega
      rw [htoNat]
      refine ⟨hiLt, ?_⟩
      rw [← bit32_test_eq_getLsbD y ⟨i, hiLt⟩]
      exact htest
    · simp only [htest, Bool.false_eq_true, ↓reduceIte]
      apply ih _ hrestLt
      rcases hcond with hacc | ⟨j, hj, hjt⟩
      · exact Or.inl hacc
      · rcases List.mem_cons.mp hj with rfl | hjrest
        · exact absurd hjt htest
        · exact Or.inr ⟨j, hjrest, hjt⟩

private theorem findFirstCell_spec (mask : BandVec)
    (hlt : (findFirstCell mask).toNat < 81) :
    hasCellBit mask ⟨(findFirstCell mask).toNat, hlt⟩ = true := by
  unfold findFirstCell at hlt ⊢
  by_cases h0 : (mask ⟨0, by omega⟩ &&& allBandCells != 0) = true
  · simp only [h0, ↓reduceIte] at hlt ⊢
    have hne : mask ⟨0, by omega⟩ &&& allBandCells ≠ 0 := by simpa using h0
    have hc := ctz27_spec (mask ⟨0, by omega⟩) hne
    unfold hasCellBit cellBand cellBitPos
    have hdiv : (ctz27 (mask ⟨0, by omega⟩ &&& allBandCells)).toNat / 27 = 0 := Nat.div_eq_of_lt hc.1
    have hmod : (ctz27 (mask ⟨0, by omega⟩ &&& allBandCells)).toNat % 27 =
        (ctz27 (mask ⟨0, by omega⟩ &&& allBandCells)).toNat := Nat.mod_eq_of_lt hc.1
    have hband : (⟨(ctz27 (mask ⟨0, by omega⟩ &&& allBandCells)).toNat / 27, by omega⟩ : Fin 4) =
        ⟨0, by omega⟩ := by ext; exact hdiv
    rw [hband, hmod]
    exact hc.2
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    by_cases h1 : (mask ⟨1, by omega⟩ &&& allBandCells != 0) = true
    · simp only [h1, ↓reduceIte] at hlt ⊢
      have hne : mask ⟨1, by omega⟩ &&& allBandCells ≠ 0 := by simpa using h1
      have hc := ctz27_spec (mask ⟨1, by omega⟩) hne
      have hadd : (27 + ctz27 (mask ⟨1, by omega⟩ &&& allBandCells)).toNat =
          27 + (ctz27 (mask ⟨1, by omega⟩ &&& allBandCells)).toNat := by
        rw [UInt8.toNat_add]; change (27 + _) % 256 = _; have := hc.1; omega
      unfold hasCellBit cellBand cellBitPos
      have hband : (⟨(27 + ctz27 (mask ⟨1, by omega⟩ &&& allBandCells)).toNat / 27, by omega⟩ : Fin 4) =
          ⟨1, by omega⟩ := by ext; dsimp only; rw [hadd]; have := hc.1; omega
      have hmod : (27 + ctz27 (mask ⟨1, by omega⟩ &&& allBandCells)).toNat % 27 =
          (ctz27 (mask ⟨1, by omega⟩ &&& allBandCells)).toNat := by rw [hadd]; have := hc.1; omega
      rw [hband, hmod]
      exact hc.2
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      by_cases h2 : (mask ⟨2, by omega⟩ &&& allBandCells != 0) = true
      · simp only [h2, ↓reduceIte] at hlt ⊢
        have hne : mask ⟨2, by omega⟩ &&& allBandCells ≠ 0 := by simpa using h2
        have hc := ctz27_spec (mask ⟨2, by omega⟩) hne
        have hadd : (54 + ctz27 (mask ⟨2, by omega⟩ &&& allBandCells)).toNat =
            54 + (ctz27 (mask ⟨2, by omega⟩ &&& allBandCells)).toNat := by
          rw [UInt8.toNat_add]; change (54 + _) % 256 = _; have := hc.1; omega
        unfold hasCellBit cellBand cellBitPos
        have hband : (⟨(54 + ctz27 (mask ⟨2, by omega⟩ &&& allBandCells)).toNat / 27, by omega⟩ : Fin 4) =
            ⟨2, by omega⟩ := by ext; dsimp only; rw [hadd]; have := hc.1; omega
        have hmod : (54 + ctz27 (mask ⟨2, by omega⟩ &&& allBandCells)).toNat % 27 =
            (ctz27 (mask ⟨2, by omega⟩ &&& allBandCells)).toNat := by rw [hadd]; have := hc.1; omega
        rw [hband, hmod]
        exact hc.2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hlt
        exact absurd hlt (by decide)

private theorem findFirstCell_le (mask : BandVec) :
    (findFirstCell mask).toNat ≤ 81 := by
  unfold findFirstCell
  by_cases h0 : (mask ⟨0, by omega⟩ &&& allBandCells != 0) = true
  · simp only [h0, ↓reduceIte]
    have hc := ctz27_spec (mask ⟨0, by omega⟩) (by simpa using h0)
    omega
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (mask ⟨1, by omega⟩ &&& allBandCells != 0) = true
    · simp only [h1, ↓reduceIte]
      have hc := ctz27_spec (mask ⟨1, by omega⟩) (by simpa using h1)
      rw [UInt8.toNat_add]; change (27 + _) % 256 ≤ 81; have := hc.1; omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (mask ⟨2, by omega⟩ &&& allBandCells != 0) = true
      · simp only [h2, ↓reduceIte]
        have hc := ctz27_spec (mask ⟨2, by omega⟩) (by simpa using h2)
        rw [UInt8.toNat_add]; change (54 + _) % 256 ≤ 81; have := hc.1; omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        decide

private theorem shiftOne16_hasBit (d : Fin 9) (bit : Fin 16) :
    hasBit ((1 : UInt16) <<< UInt16.ofNat d.val) bit.val = decide (bit.val = d.val) := by
  revert d bit; decide

private theorem and_shiftOne32_bne_zero (x : UInt32) (pos : Fin 27) :
    ((x &&& ((1 : UInt32) <<< UInt32.ofNat pos.val)) != 0) = x.toBitVec.getLsbD pos.val := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simp only [bne_iff_ne, ne_eq] at h
    cases hb : x.toBitVec.getLsbD pos.val with
    | true => rfl
    | false =>
      exfalso; apply h
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_zero, BitVec.getLsbD_zero]
      rw [shiftOne32_getLsbD_fin32 pos ⟨k, hk⟩]
      by_cases hkeq : k = pos.val
      · subst hkeq; simp [hb]
      · simp [hkeq]
  · intro h
    simp only [bne_iff_ne, ne_eq]
    intro hzero
    have hp : (x &&& ((1 : UInt32) <<< UInt32.ofNat pos.val)).toBitVec.getLsbD pos.val = false := by
      rw [hzero]; simp
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, shiftOne32_getLsbD pos pos] at hp
    simp [h] at hp

private theorem foldl_cellCandidates_hasBit (ds : List (Fin 9)) (f : Fin 9 → Bool)
    (acc : UInt16) (bit : Fin 16) :
    hasBit (ds.foldl (fun a d => if f d then a ||| ((1 : UInt16) <<< UInt16.ofNat d.val) else a) acc) bit.val =
      (hasBit acc bit.val || ds.any (fun d => f d && decide (bit.val = d.val))) := by
  induction ds generalizing acc with
  | nil => simp
  | cons d rest ih =>
    rw [List.foldl_cons, ih]
    by_cases hfd : f d = true
    · simp only [hfd, ↓reduceIte, List.any_cons, Bool.true_and, hasBit, UInt16.toBitVec_or,
        BitVec.getLsbD_or, Bool.or_assoc]
      congr 1; congr 1
      exact shiftOne16_hasBit d bit
    · simp only [hfd, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_and, Bool.false_or]

private theorem cellCandidates_hasBit (state : State) (cell : Fin 81) (bit : Fin 16) :
    hasBit (cellCandidates state (UInt8.ofNat cell.val)) bit.val =
      if h : bit.val < 9 then hasCellBit (state.candidates ⟨bit.val, h⟩) cell else false := by
  have hcellNat : (UInt8.ofNat cell.val).toNat = cell.val := by rw [UInt8.toNat_ofNat']; omega
  have hcellLt : (UInt8.ofNat cell.val).toNat < 81 := by omega
  have hcellEq : (⟨(UInt8.ofNat cell.val).toNat, hcellLt⟩ : Fin 81) = cell := by ext; exact hcellNat
  unfold cellCandidates
  simp only [dite_eq_left hcellLt, hcellEq]
  rw [foldl_cellCandidates_hasBit (List.finRange 9)
    (fun d => (state.candidates d (cellBand cell) &&& ((1 : UInt32) <<< UInt32.ofNat (cellBitPos cell))) != 0)
    0 bit]
  have hzero : hasBit 0 bit.val = false := by simp [hasBit]
  rw [hzero, Bool.false_or]
  by_cases h9 : bit.val < 9
  · simp only [dite_eq_left h9]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨d, htest, hdeq⟩
      have hd : d = ⟨bit.val, h9⟩ := by ext; exact hdeq.symm
      subst hd
      rw [and_shiftOne32_bne_zero _ ⟨cellBitPos cell, by unfold cellBitPos; omega⟩] at htest
      exact htest
    · intro hcand
      refine ⟨⟨bit.val, h9⟩, ?_, rfl⟩
      rw [and_shiftOne32_bne_zero _ ⟨cellBitPos cell, by unfold cellBitPos; omega⟩]
      exact hcand
  · simp only [dite_eq_right h9]
    rw [Bool.eq_false_iff]
    intro h
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, _, hdeq⟩ := h
    omega

private theorem bit16_test_eq_hasBit (x : UInt16) (i : Fin 16) :
    (((x >>> UInt16.ofNat i.val) &&& 1) != 0) = hasBit x i.val := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simp only [bne_iff_ne, ne_eq] at h
    have h0 : ((x >>> UInt16.ofNat i.val) &&& 1).toBitVec.getLsbD 0 = true := by
      cases hb : ((x >>> UInt16.ofNat i.val) &&& 1).toBitVec.getLsbD 0 with
      | true => rfl
      | false =>
        exfalso; apply h
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, UInt16.toBitVec_zero, BitVec.getLsbD_zero]
        by_cases hk0 : k = 0
        · subst hk0; simpa [UInt16.toBitVec_and, BitVec.getLsbD_and] using hb
        · rw [one16_getLsbD ⟨k, hk⟩]; simp [hk0]
    simp [UInt16.toBitVec_and, UInt16.toBitVec_shiftRight, UInt16.toNat_ofNat',
      Nat.mod_eq_of_lt i.isLt] at h0
    exact h0
  · intro h
    simp only [bne_iff_ne, ne_eq]
    intro hzero
    have h0 : ((x >>> UInt16.ofNat i.val) &&& 1).toBitVec.getLsbD 0 = false := by
      rw [hzero]; simp
    have h' : x.toBitVec.getLsbD i.val = true := h
    simp [UInt16.toBitVec_and, UInt16.toBitVec_shiftRight, UInt16.toNat_ofNat',
      Nat.mod_eq_of_lt i.isLt] at h0
    rw [BitVec.getLsbD_eq_getElem i.isLt, h0] at h'
    cases h'

private theorem ctz16_spec (x : UInt16) (hx : x ≠ 0) :
    let pos := ctz16 x
    pos.toNat < 16 ∧ hasBit x pos.toNat = true := by
  have hmem : ∃ i ∈ (List.range 16).reverse, ((x >>> UInt16.ofNat i) &&& 1) != 0 := by
    apply Classical.byContradiction
    intro hnone
    apply hx
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [UInt16.toBitVec_zero, BitVec.getLsbD_zero]
    have hmk : k ∈ (List.range 16).reverse := List.mem_reverse.mpr (List.mem_range.mpr hk)
    have hfalse : (((x >>> UInt16.ofNat k) &&& 1) != 0) = false := by
      cases hc : (((x >>> UInt16.ofNat k) &&& 1) != 0) with
      | false => rfl
      | true => exact absurd ⟨k, hmk, hc⟩ hnone
    rw [bit16_test_eq_hasBit x ⟨k, hk⟩] at hfalse
    exact hfalse
  suffices hfold : ∀ (is : List Nat) (acc : UInt8),
      (∀ i ∈ is, i < 16) →
      ((acc.toNat < 16 ∧ hasBit x acc.toNat = true) ∨
        ∃ i ∈ is, ((x >>> UInt16.ofNat i) &&& 1) != 0) →
      let r := is.foldl
        (fun a i => if ((x >>> UInt16.ofNat i) &&& 1) != 0 then UInt8.ofNat i else a) acc
      r.toNat < 16 ∧ hasBit x r.toNat = true by
    exact hfold (List.range 16).reverse 16
      (fun i hi => List.mem_range.mp (List.mem_reverse.mp hi)) (Or.inr hmem)
  intro is
  induction is with
  | nil =>
    intro acc _ hcond
    rcases hcond with hacc | ⟨i, hi, _⟩
    · exact hacc
    · cases hi
  | cons i rest ih =>
    intro acc hlt hcond
    rw [List.foldl_cons]
    have hiLt : i < 16 := hlt i (by simp)
    have hrestLt : ∀ j ∈ rest, j < 16 := fun j hj => hlt j (by simp [hj])
    by_cases htest : (((x >>> UInt16.ofNat i) &&& 1) != 0) = true
    · simp only [htest, ↓reduceIte]
      apply ih _ hrestLt; left
      have htoNat : (UInt8.ofNat i).toNat = i := by rw [UInt8.toNat_ofNat']; omega
      rw [htoNat]
      refine ⟨hiLt, ?_⟩
      rw [← bit16_test_eq_hasBit x ⟨i, hiLt⟩]
      exact htest
    · simp only [htest, Bool.false_eq_true, ↓reduceIte]
      apply ih _ hrestLt
      rcases hcond with hacc | ⟨j, hj, hjt⟩
      · exact Or.inl hacc
      · rcases List.mem_cons.mp hj with rfl | hjrest
        · exact absurd hjt htest
        · exact Or.inr ⟨j, hjrest, hjt⟩

theorem stepNakedSingle_preserves (puzzle solution : Grid) (state : State)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    let res := stepNakedSingle state
    res.1 ≠ .contradiction ∧ SolutionFitsState solution res.2 := by
  dsimp only
  unfold stepNakedSingle
  have hnoContra := hasContradiction_false_of_fits solution state hfits
  simp only [hnoContra, Bool.false_eq_true, ↓reduceIte]
  by_cases hdone : (findFirstCell (scanNakedSingles state) == 81) = true
  · simp only [hdone, ↓reduceIte]
    exact ⟨by decide, hfits⟩
  · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
    have hne81 : (findFirstCell (scanNakedSingles state)).toNat ≠ 81 := by
      intro heq; apply hdone; simp only [beq_iff_eq]
      exact uint8_eq_of_toNat heq
    have hle81 := findFirstCell_le (scanNakedSingles state)
    have hcellLt : (findFirstCell (scanNakedSingles state)).toNat < 81 := by omega
    let cellFin : Fin 81 := ⟨(findFirstCell (scanNakedSingles state)).toNat, hcellLt⟩
    have hcellByte : UInt8.ofNat cellFin.val = findFirstCell (scanNakedSingles state) := by
      apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
    have hnaked : hasCellBit (scanNakedSingles state) cellFin = true :=
      findFirstCell_spec (scanNakedSingles state) hcellLt
    obtain ⟨hsolDigit, hsolCand⟩ := hfits cellFin
    have hmaskNe : cellCandidates state (findFirstCell (scanNakedSingles state)) ≠ 0 := by
      intro hzero
      have hbit := cellCandidates_hasBit state cellFin ⟨(solution cellFin).toNat - 1, by omega⟩
      rw [hcellByte, hzero] at hbit
      have h9 : (solution cellFin).toNat - 1 < 9 := by omega
      simp only [hasBit, UInt16.toBitVec_zero, BitVec.getLsbD_zero, dite_eq_left h9] at hbit
      rw [hsolCand] at hbit
      cases hbit
    have hmaskEqFalse : (cellCandidates state (findFirstCell (scanNakedSingles state)) == 0) = false := by
      simp [hmaskNe]
    simp only [hmaskEqFalse, Bool.false_eq_true, ↓reduceIte]
    have hctz := ctz16_spec (cellCandidates state (findFirstCell (scanNakedSingles state))) hmaskNe
    have hbitCtz := cellCandidates_hasBit state cellFin ⟨(ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state)))).toNat, hctz.1⟩
    rw [hcellByte] at hbitCtz
    have hctzBit : hasBit (cellCandidates state (findFirstCell (scanNakedSingles state)))
        (ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state)))).toNat = true := hctz.2
    rw [hbitCtz] at hctzBit
    have hctzLt9 : (ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state)))).toNat < 9 := by
      by_cases h9 : (ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state)))).toNat < 9
      · exact h9
      · simp only [dite_eq_right h9] at hctzBit; cases hctzBit
    simp only [dite_eq_left hctzLt9] at hctzBit
    let dFin : Fin 9 := ⟨(ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state)))).toNat, hctzLt9⟩
    have hdigitEq : UInt8.ofNat (dFin.val + 1) = solution cellFin :=
      scanNakedSingles_unique solution state cellFin dFin hfits hnaked hctzBit
    have hdigitAdd : ctz16 (cellCandidates state (findFirstCell (scanNakedSingles state))) + 1 =
        solution cellFin := by
      rw [← hdigitEq]
      apply uint8_eq_of_toNat
      rw [UInt8.toNat_add, UInt8.toNat_ofNat']
      change (_ + 1) % 256 = _
      dsimp [dFin]
    rw [hdigitAdd, ← hcellByte]
    have hassign := assignCell_preserves puzzle solution state cellFin hsol hfits
    simp only [hassign.1, ↓reduceIte]
    exact ⟨by decide, hassign.2⟩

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

private theorem keepSingleBit_unique (w : UInt32) (h : (w &&& (w - 1)) = 0)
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

private theorem rowBits_getLsbD (k : Fin 32) :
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

private theorem keepSingleBit_eq_true (v : BandVec) (band : Fin 4) (k : Fin 32)
    (h : (keepSingleBit v band).toBitVec.getLsbD k.val = true) :
    (v band &&& (v band - 1)) = 0 ∧ (v band).toBitVec.getLsbD k.val = true := by
  unfold keepSingleBit at h
  by_cases hs : ((v band &&& (v band - 1)) == 0) = true
  · simp only [hs, ↓reduceIte] at h
    exact ⟨by simpa using hs, h⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    simp at h

private theorem shiftLeft9_getLsbD (x : UInt32) (k : Fin 32) :
    (x <<< 9).toBitVec.getLsbD k.val = (decide (9 ≤ k.val) && x.toBitVec.getLsbD (k.val - 9)) := by
  by_cases h9 : 9 ≤ k.val
  · simp [UInt32.toBitVec_shiftLeft, k.isLt, h9, show ¬(k.val < 9) by omega,
      BitVec.getLsbD_eq_getElem (by omega : k.val - 9 < 32)]
  · simp [UInt32.toBitVec_shiftLeft, k.isLt, h9, show k.val < 9 by omega]

private theorem shiftLeft18_getLsbD (x : UInt32) (k : Fin 32) :
    (x <<< 18).toBitVec.getLsbD k.val = (decide (18 ≤ k.val) && x.toBitVec.getLsbD (k.val - 18)) := by
  by_cases h18 : 18 ≤ k.val
  · simp [UInt32.toBitVec_shiftLeft, k.isLt, h18, show ¬(k.val < 18) by omega,
      BitVec.getLsbD_eq_getElem (by omega : k.val - 18 < 32)]
  · simp [UInt32.toBitVec_shiftLeft, k.isLt, h18, show k.val < 18 by omega]

private theorem shiftRight9_getLsbD (x : UInt32) (k : Fin 9) :
    (x >>> 9).toBitVec.getLsbD k.val = x.toBitVec.getLsbD (9 + k.val) := by
  simp [UInt32.toBitVec_shiftRight, Nat.add_comm]

private theorem shiftRight18_getLsbD (x : UInt32) (k : Fin 9) :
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

private theorem applyBoxLineDigit_preserves (puzzle solution : Grid) (acc : Bool × State)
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

private theorem hasCellBit_of_vecNonZero_and_cellMask (v : BandVec) (cell : Fin 81)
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

private theorem exists_cell_of_vecNonZero_and_allCellsMask (v : BandVec)
    (h : vecNonZero (bandVecAnd v allCellsMask) = true) :
    ∃ cell : Fin 81, hasCellBit v cell = true := by
  by_cases hex : ∃ cell : Fin 81, hasCellBit v cell = true
  · exact hex
  · exfalso
    have hall : ∀ cell : Fin 81, hasCellBit v cell = false := by
      intro cell
      cases hc : hasCellBit v cell with
      | false => rfl
      | true => exact absurd ⟨cell, hc⟩ hex
    have hzero : ∀ b : Fin 3, bandVecAnd v allCellsMask ⟨b.val, by omega⟩ = 0 := by
      intro b
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [bandVecAnd, allCellsMask, UInt32.toBitVec_and, BitVec.getLsbD_and,
        UInt32.toBitVec_zero, BitVec.getLsbD_zero, b.isLt, ↓reduceIte, allBandCells_getLsbD_iff ⟨k, hk⟩]
      by_cases hk27 : k < 27
      · simp only [hk27, decide_true, Bool.and_true]
        let cell : Fin 81 := ⟨b.val * 27 + k, by omega⟩
        have hc := hall cell
        unfold hasCellBit at hc
        have hcb : cellBand cell = ⟨b.val, by omega⟩ := by ext; dsimp [cellBand, cell]; omega
        have hbp : cellBitPos cell = k := by dsimp [cellBitPos, cell]; omega
        rw [hcb, hbp] at hc; exact hc
      · simp [hk27]
    unfold vecNonZero at h
    rw [hzero ⟨0, by omega⟩, hzero ⟨1, by omega⟩, hzero ⟨2, by omega⟩] at h
    cases h

private theorem assignCell_measure_lt (state : State) (cell : Fin 81) (digit : UInt8)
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

private theorem stepNakedSingle_done_eq (state : State)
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

private theorem stepHiddenSingle_done_eq (state : State)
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

private theorem reduceBoxLineForDigit_subset (v : BandVec) (cell : Fin 81)
    (h : hasCellBit (reduceBoxLineForDigit v) cell = true) :
    hasCellBit v cell = true := by
  unfold reduceBoxLineForDigit hasCellBit bandVecAnd at h
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at h
  exact h.1

private theorem applyBoxLineDigit_measure (acc : Bool × State) (digit : UInt8) :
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

private theorem foldl_applyBoxLineDigit_measure (ds : List (Fin 9)) (acc : Bool × State) :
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

def bandVecXor (a b : BandVec) : BandVec :=
  fun band => a band ^^^ b band

def fullAdderSum (a b c : BandVec) : BandVec :=
  bandVecXor (bandVecXor a b) c

def fullAdderCarry (a b c : BandVec) : BandVec :=
  bandVecOr (bandVecAnd a b) (bandVecAnd (bandVecXor a b) c)

def pickMinMask (unassigned : BandVec) : List BandVec → BandVec
  | [] => unassigned
  | m :: rest =>
    let masked := bandVecAnd m unassigned
    if vecNonZero masked then masked else pickMinMask unassigned rest

def scanMinCandidates (state : State) : BandVec :=
  let unassigned := bandVecAnd (bandVecNot state.assigned) allCellsMask
  let c0 := state.candidates ⟨0, by omega⟩
  let c1 := state.candidates ⟨1, by omega⟩
  let c2 := state.candidates ⟨2, by omega⟩
  let c3 := state.candidates ⟨3, by omega⟩
  let c4 := state.candidates ⟨4, by omega⟩
  let c5 := state.candidates ⟨5, by omega⟩
  let c6 := state.candidates ⟨6, by omega⟩
  let c7 := state.candidates ⟨7, by omega⟩
  let c8 := state.candidates ⟨8, by omega⟩
  let s0 := fullAdderSum c0 c1 c2
  let k0 := fullAdderCarry c0 c1 c2
  let s1 := fullAdderSum c3 c4 c5
  let k1 := fullAdderCarry c3 c4 c5
  let s2 := fullAdderSum c6 c7 c8
  let k2 := fullAdderCarry c6 c7 c8
  let b0 := fullAdderSum s0 s1 s2
  let ka := fullAdderCarry s0 s1 s2
  let t1 := fullAdderSum k0 k1 k2
  let kb := fullAdderCarry k0 k1 k2
  let b1 := bandVecXor t1 ka
  let kc := bandVecAnd t1 ka
  let b2 := bandVecXor kb kc
  let b3 := bandVecAnd kb kc
  let nb0 := bandVecNot b0
  let nb1 := bandVecNot b1
  let nb2 := bandVecNot b2
  let nb3 := bandVecNot b3
  pickMinMask unassigned [
    bandVecAnd (bandVecAnd (bandVecAnd nb3 nb2) b1) nb0,
    bandVecAnd (bandVecAnd (bandVecAnd nb3 nb2) b1) b0,
    bandVecAnd (bandVecAnd (bandVecAnd nb3 b2) nb1) nb0,
    bandVecAnd (bandVecAnd (bandVecAnd nb3 b2) nb1) b0,
    bandVecAnd (bandVecAnd (bandVecAnd nb3 b2) b1) nb0,
    bandVecAnd (bandVecAnd (bandVecAnd nb3 b2) b1) b0,
    bandVecAnd (bandVecAnd (bandVecAnd b3 nb2) nb1) nb0,
    bandVecAnd (bandVecAnd (bandVecAnd b3 nb2) nb1) b0
  ]

def popcount32 (x : UInt32) : UInt8 :=
  (List.range 32).foldl (fun acc i => if x.toBitVec.getLsbD i then acc + 1 else acc) 0

def unassignedPeerCount (unassigned : BandVec) (cell : Fin 81) : UInt8 :=
  let peers := bandVecAnd unassigned (bandVecNot (peerClearMask cell))
  popcount32 (peers ⟨0, by omega⟩) + popcount32 (peers ⟨1, by omega⟩) +
    popcount32 (peers ⟨2, by omega⟩)

def stepSelectBranchCellBand (acc : UInt32 × UInt8 × UInt8) (unassigned : BandVec)
    (bandStart : UInt8) : Bool × UInt32 × UInt8 × UInt8 :=
  let (mask, bestCell, bestScore) := acc
  let m := mask &&& allBandCells
  if m == 0 || bandStart > 54 then
    (false, mask, bestCell, bestScore)
  else
    let bit := ctz27 m
    let nextMask := m &&& (m - 1)
    let cell := bandStart + bit
    if hlt : cell.toNat < 81 then
      let score := unassignedPeerCount unassigned ⟨cell.toNat, hlt⟩
      if score > bestScore then
        (true, nextMask, cell, score)
      else
        (true, nextMask, bestCell, bestScore)
    else
      (false, nextMask, bestCell, bestScore)

def selectBranchBand (best : UInt8 × UInt8) (unassigned : BandVec) (bandStart : UInt8)
    (initMask : UInt32) : UInt8 × UInt8 :=
  let m0 := initMask &&& allBandCells
  let step : Bool × UInt32 × UInt8 × UInt8 → Nat → Bool × UInt32 × UInt8 × UInt8 :=
    fun (cont, mask, curCell, curScore) _ =>
      if !cont then (false, mask, curCell, curScore)
      else stepSelectBranchCellBand (mask, curCell, curScore) unassigned bandStart
  let (_, _, finalCell, finalScore) :=
    (List.range 8).foldl step (m0 != 0, m0, best.1, best.2)
  (finalCell, finalScore)

def selectBranchCell (state : State) : UInt8 :=
  let minMask := scanMinCandidates state
  let first := findFirstCell minMask
  if first == 81 then 81
  else
    let b0 := minMask ⟨0, by omega⟩ &&& allBandCells
    let b1 := minMask ⟨1, by omega⟩ &&& allBandCells
    let b2 := minMask ⟨2, by omega⟩ &&& allBandCells
    let total : UInt32 :=
      (popcount32 b0).toUInt32 + (popcount32 b1).toUInt32 + (popcount32 b2).toUInt32
    if total == 1 then first
    else
      let unassigned := bandVecAnd (bandVecNot state.assigned) allCellsMask
      let best0 := selectBranchBand (first, 0) unassigned 0 b0
      let best1 := selectBranchBand best0 unassigned 27 b1
      (selectBranchBand best1 unassigned 54 b2).1

def AllAssigned (state : State) : Prop :=
  ∀ cell : Fin 81, hasCellBit state.assigned cell = true

private theorem unassigned_hasCellBit (state : State) (cell : Fin 81) :
    hasCellBit (bandVecAnd (bandVecNot state.assigned) allCellsMask) cell =
      !hasCellBit state.assigned cell := by
  unfold hasCellBit bandVecAnd bandVecNot allCellsMask
  have hlt3 : (cellBand cell).val < 3 := by dsimp [cellBand]; omega
  have hlt27 : cellBitPos cell < 27 := by unfold cellBitPos; omega
  have hlt32 : cellBitPos cell < 32 := by omega
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
    hlt3, ↓reduceIte, allBandCells_getLsbD ⟨cellBitPos cell, hlt27⟩, decide_eq_true hlt32,
    Bool.true_and, Bool.and_true]

private theorem exists_cell_of_vecNonZero_masked (a b : BandVec)
    (h : vecNonZero (bandVecAnd a (bandVecAnd b allCellsMask)) = true) :
    ∃ cell : Fin 81, hasCellBit (bandVecAnd a (bandVecAnd b allCellsMask)) cell = true := by
  have heq : bandVecAnd a (bandVecAnd b allCellsMask) = bandVecAnd (bandVecAnd a b) allCellsMask := by
    funext band
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
    intro k _
    simp only [bandVecAnd, UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]
  rw [heq] at h ⊢
  obtain ⟨cell, hcell⟩ := exists_cell_of_vecNonZero_and_allCellsMask (bandVecAnd a b) h
  refine ⟨cell, ?_⟩
  unfold hasCellBit bandVecAnd allCellsMask
  have hlt3 : (cellBand cell).val < 3 := by dsimp [cellBand]; omega
  have hlt27 : cellBitPos cell < 27 := by unfold cellBitPos; omega
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, hlt3, ↓reduceIte,
    allBandCells_getLsbD ⟨cellBitPos cell, hlt27⟩, Bool.and_true]
  unfold hasCellBit bandVecAnd at hcell
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and] at hcell
  exact hcell

private theorem pickMinMask_unassigned (state : State) (ms : List BandVec) (cell : Fin 81)
    (h : hasCellBit (pickMinMask (bandVecAnd (bandVecNot state.assigned) allCellsMask) ms) cell = true) :
    hasCellBit state.assigned cell = false := by
  induction ms with
  | nil =>
    unfold pickMinMask at h
    rw [unassigned_hasCellBit] at h
    simpa using h
  | cons m rest ih =>
    unfold pickMinMask at h
    dsimp only at h
    by_cases hnz : vecNonZero (bandVecAnd m (bandVecAnd (bandVecNot state.assigned) allCellsMask)) = true
    · simp only [hnz, ↓reduceIte] at h
      unfold hasCellBit bandVecAnd at h
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at h
      have hu : hasCellBit (bandVecAnd (bandVecNot state.assigned) allCellsMask) cell = true := h.2
      rw [unassigned_hasCellBit] at hu
      simpa using hu
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

private theorem pickMinMask_exists (state : State) (ms : List BandVec) (cell : Fin 81)
    (hu : hasCellBit state.assigned cell = false) :
    ∃ c : Fin 81,
      hasCellBit (pickMinMask (bandVecAnd (bandVecNot state.assigned) allCellsMask) ms) c = true := by
  induction ms with
  | nil =>
    unfold pickMinMask
    refine ⟨cell, ?_⟩
    rw [unassigned_hasCellBit, hu]; rfl
  | cons m rest ih =>
    unfold pickMinMask
    dsimp only
    by_cases hnz : vecNonZero (bandVecAnd m (bandVecAnd (bandVecNot state.assigned) allCellsMask)) = true
    · simp only [hnz, ↓reduceIte]
      exact exists_cell_of_vecNonZero_masked m (bandVecNot state.assigned) hnz
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem scanMinCandidates_unassigned (state : State) (cell : Fin 81)
    (h : hasCellBit (scanMinCandidates state) cell = true) :
    hasCellBit state.assigned cell = false :=
  pickMinMask_unassigned state _ cell h

private theorem findFirstCell_lt_81_of_hasCellBit (mask : BandVec) (cell : Fin 81)
    (h : hasCellBit mask cell = true) :
    (findFirstCell mask).toNat < 81 := by
  have hneOfBit : ∀ (b : Fin 3), cellBand cell = ⟨b.val, by omega⟩ →
      mask ⟨b.val, by omega⟩ &&& allBandCells ≠ 0 := by
    intro b hcb hzero
    have hz : (mask ⟨b.val, by omega⟩ &&& allBandCells).toBitVec.getLsbD (cellBitPos cell) = false := by
      rw [hzero]; simp
    have hlt27 : cellBitPos cell < 27 := by unfold cellBitPos; omega
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, allBandCells_getLsbD ⟨cellBitPos cell, hlt27⟩,
      Bool.and_true] at hz
    unfold hasCellBit at h; rw [hcb] at h; rw [h] at hz; cases hz
  unfold findFirstCell
  by_cases h0 : (mask ⟨0, by omega⟩ &&& allBandCells != 0) = true
  · simp only [h0, ↓reduceIte]
    have hc := ctz27_spec (mask ⟨0, by omega⟩) (by simpa using h0)
    omega
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (mask ⟨1, by omega⟩ &&& allBandCells != 0) = true
    · simp only [h1, ↓reduceIte]
      have hc := ctz27_spec (mask ⟨1, by omega⟩) (by simpa using h1)
      rw [UInt8.toNat_add]; change (27 + _) % 256 < 81; have := hc.1; omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (mask ⟨2, by omega⟩ &&& allBandCells != 0) = true
      · simp only [h2, ↓reduceIte]
        have hc := ctz27_spec (mask ⟨2, by omega⟩) (by simpa using h2)
        rw [UInt8.toNat_add]; change (54 + _) % 256 < 81; have := hc.1; omega
      · exfalso
        have hcb : (cellBand cell).val = 0 ∨ (cellBand cell).val = 1 ∨ (cellBand cell).val = 2 := by
          dsimp [cellBand]; omega
        rcases hcb with hb | hb | hb
        · exact hneOfBit ⟨0, by omega⟩ (by ext; exact hb) (by simpa using h0)
        · exact hneOfBit ⟨1, by omega⟩ (by ext; exact hb) (by simpa using h1)
        · exact hneOfBit ⟨2, by omega⟩ (by ext; exact hb) (by simpa using h2)

private theorem selectBranchBand_preserves (minMask unassigned : BandVec) (b : Fin 3)
    (init : UInt8 × UInt8) (initMask : UInt32)
    (hinit : ∃ h : init.1.toNat < 81, hasCellBit minMask ⟨init.1.toNat, h⟩ = true)
    (hmask : ∀ k < 27, (initMask &&& allBandCells).toBitVec.getLsbD k = true →
      (minMask ⟨b.val, by omega⟩).toBitVec.getLsbD k = true) :
    let res := selectBranchBand init unassigned (UInt8.ofNat (27 * b.val)) initMask
    ∃ h : res.1.toNat < 81, hasCellBit minMask ⟨res.1.toNat, h⟩ = true := by
  have hInv : ∀ (xs : List Nat) (st : Bool × UInt32 × UInt8 × UInt8),
      (∃ h : st.2.2.1.toNat < 81, hasCellBit minMask ⟨st.2.2.1.toNat, h⟩ = true) →
      (∀ k < 27, (st.2.1 &&& allBandCells).toBitVec.getLsbD k = true →
        (minMask ⟨b.val, by omega⟩).toBitVec.getLsbD k = true) →
      let step : Bool × UInt32 × UInt8 × UInt8 → Nat → Bool × UInt32 × UInt8 × UInt8 :=
        fun (cont, mask, bc, bs) _ =>
          if !cont then (false, mask, bc, bs)
          else stepSelectBranchCellBand (mask, bc, bs) unassigned (UInt8.ofNat (27 * b.val))
      let r := xs.foldl step st
      ∃ h : r.2.2.1.toNat < 81, hasCellBit minMask ⟨r.2.2.1.toNat, h⟩ = true := by
    intro xs
    induction xs with
    | nil =>
      intro st hbc _
      exact hbc
    | cons _ rest ih =>
      intro st hbc hsub
      dsimp only [List.foldl]
      rcases st with ⟨cont, mask, bc, bs⟩
      cases cont with
      | false =>
        exact ih (false, mask, bc, bs) hbc hsub
      | true =>
        dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stepSelectBranchCellBand]
        by_cases hstop : ((mask &&& allBandCells) == 0 || (UInt8.ofNat (27 * b.val) > 54)) = true
        · simp only [hstop, ↓reduceIte]
          exact ih (false, mask, bc, bs) hbc hsub
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
          have hne0 : mask &&& allBandCells ≠ 0 := by
            intro hz
            have : ((mask &&& allBandCells) == 0 || (UInt8.ofNat (27 * b.val) > 54)) = true := by
              simp [hz]
            exact hstop this
          have hctz := ctz27_spec mask hne0
          have hsubNext : ∀ k < 27,
              (((mask &&& allBandCells) &&& ((mask &&& allBandCells) - 1)) &&& allBandCells).toBitVec.getLsbD k = true →
              (minMask ⟨b.val, by omega⟩).toBitVec.getLsbD k = true := by
            intro k hk hbit
            simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hbit
            exact hsub k hk (by simpa [UInt32.toBitVec_and, BitVec.getLsbD_and] using hbit.1.1)
          have hcellEq : (UInt8.ofNat (27 * b.val) + ctz27 (mask &&& allBandCells)).toNat =
              27 * b.val + (ctz27 (mask &&& allBandCells)).toNat := by
            rw [UInt8.toNat_add, UInt8.toNat_ofNat']
            have := hctz.1
            omega
          have hcellLt : (UInt8.ofNat (27 * b.val) + ctz27 (mask &&& allBandCells)).toNat < 81 := by
            have := hctz.1; omega
          have hcellBit : hasCellBit minMask
              ⟨(UInt8.ofNat (27 * b.val) + ctz27 (mask &&& allBandCells)).toNat, hcellLt⟩ = true := by
            unfold hasCellBit
            have hband : cellBand ⟨(UInt8.ofNat (27 * b.val) + ctz27 (mask &&& allBandCells)).toNat, hcellLt⟩ =
                ⟨b.val, by omega⟩ := by
              ext; dsimp [cellBand]; have := hctz.1; omega
            have hpos : cellBitPos ⟨(UInt8.ofNat (27 * b.val) + ctz27 (mask &&& allBandCells)).toNat, hcellLt⟩ =
                (ctz27 (mask &&& allBandCells)).toNat := by
              unfold cellBitPos; dsimp only; have := hctz.1; omega
            rw [hband, hpos]
            apply hsub _ hctz.1
            rw [UInt32.toBitVec_and, BitVec.getLsbD_and,
              allBandCells_getLsbD ⟨(ctz27 (mask &&& allBandCells)).toNat, hctz.1⟩, Bool.and_true]
            exact hctz.2
          simp only [hcellLt, ↓reduceDIte]
          by_cases hgt : unassignedPeerCount unassigned
              ⟨(UInt8.ofNat (27 * b.val) + ctz27 (mask &&& allBandCells)).toNat, hcellLt⟩ > bs
          · simp only [hgt, ↓reduceIte]
            exact ih _ ⟨hcellLt, hcellBit⟩ hsubNext
          · simp only [hgt, ↓reduceIte]
            exact ih _ hbc hsubNext
  unfold selectBranchBand
  apply hInv (List.range 8)
  · exact hinit
  · intro k hk hbit
    apply hmask k hk
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hbit ⊢
    exact hbit.1

private theorem selectBranchCell_spec (state : State) :
    (findFirstCell (scanMinCandidates state) = 81 ∧ selectBranchCell state = 81) ∨
    (∃ h : (selectBranchCell state).toNat < 81,
      hasCellBit (scanMinCandidates state) ⟨(selectBranchCell state).toNat, h⟩ = true) := by
  unfold selectBranchCell
  dsimp only
  by_cases h81 : findFirstCell (scanMinCandidates state) = 81
  · left
    exact ⟨h81, by simp [h81]⟩
  · right
    have hbeq : (findFirstCell (scanMinCandidates state) == 81) = false := by
      simp [h81]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hle := findFirstCell_le (scanMinCandidates state)
    have hne : (findFirstCell (scanMinCandidates state)).toNat ≠ 81 := by
      intro heq; apply h81; exact uint8_eq_of_toNat heq
    have hlt : (findFirstCell (scanMinCandidates state)).toNat < 81 := by omega
    have hfirst : ∃ h : (findFirstCell (scanMinCandidates state)).toNat < 81,
        hasCellBit (scanMinCandidates state) ⟨(findFirstCell (scanMinCandidates state)).toNat, h⟩ = true :=
      ⟨hlt, findFirstCell_spec (scanMinCandidates state) hlt⟩
    split
    · exact hfirst
    · have hsubBand : ∀ (b : Fin 3) (k : Nat), k < 27 →
          (((scanMinCandidates state ⟨b.val, by omega⟩ &&& allBandCells) &&& allBandCells).toBitVec.getLsbD k = true) →
          (scanMinCandidates state ⟨b.val, by omega⟩).toBitVec.getLsbD k = true := by
        intro b k _ hb
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hb
        exact hb.1.1
      have h0 := selectBranchBand_preserves (scanMinCandidates state)
        (bandVecAnd (bandVecNot state.assigned) allCellsMask) ⟨0, by omega⟩
        (findFirstCell (scanMinCandidates state), 0)
        (scanMinCandidates state ⟨0, by omega⟩ &&& allBandCells) hfirst (hsubBand ⟨0, by omega⟩)
      have h1 := selectBranchBand_preserves (scanMinCandidates state)
        (bandVecAnd (bandVecNot state.assigned) allCellsMask) ⟨1, by omega⟩
        _ (scanMinCandidates state ⟨1, by omega⟩ &&& allBandCells) h0 (hsubBand ⟨1, by omega⟩)
      exact selectBranchBand_preserves (scanMinCandidates state)
        (bandVecAnd (bandVecNot state.assigned) allCellsMask) ⟨2, by omega⟩
        _ (scanMinCandidates state ⟨2, by omega⟩ &&& allBandCells) h1 (hsubBand ⟨2, by omega⟩)

theorem selectBranchCell_le (state : State) : (selectBranchCell state).toNat ≤ 81 := by
  rcases selectBranchCell_spec state with ⟨_, h81⟩ | ⟨hlt, _⟩
  · rw [h81]; decide
  · omega

theorem selectBranchCell_unassigned (state : State)
    (h : (selectBranchCell state).toNat < 81) :
    hasCellBit state.assigned ⟨(selectBranchCell state).toNat, h⟩ = false := by
  rcases selectBranchCell_spec state with ⟨_, h81⟩ | ⟨_, hbit⟩
  · exfalso
    have h81n : (81 : UInt8).toNat = 81 := by decide
    rw [h81] at h
    omega
  · exact scanMinCandidates_unassigned state ⟨(selectBranchCell state).toNat, h⟩ hbit

theorem selectBranchCell_eq_81_iff_allAssigned (state : State) :
    selectBranchCell state = 81 ↔ AllAssigned state := by
  constructor
  · intro h81 cell
    cases hc : hasCellBit state.assigned cell with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨c, hc'⟩ := pickMinMask_exists state _ cell hc
      have hlt := findFirstCell_lt_81_of_hasCellBit (scanMinCandidates state) c hc'
      have h81n : (81 : UInt8).toNat = 81 := by decide
      rcases selectBranchCell_spec state with ⟨hf81, _⟩ | ⟨hs81, _⟩
      · rw [hf81] at hlt; omega
      · rw [h81] at hs81; omega
  · intro hall
    by_cases h81 : selectBranchCell state = 81
    · exact h81
    · exfalso
      have hle := selectBranchCell_le state
      have hne : (selectBranchCell state).toNat ≠ 81 := by
        intro heq; apply h81; exact uint8_eq_of_toNat heq
      have hlt : (selectBranchCell state).toNat < 81 := by omega
      have hf := selectBranchCell_unassigned state hlt
      have ht := hall ⟨(selectBranchCell state).toNat, hlt⟩
      rw [ht] at hf; cases hf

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

private theorem assignCell_cand_subset (state : State) (cell digit : UInt8) (d : Fin 9)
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

private theorem applyBoxLineDigit_consistent (puzzle : Grid) (acc : Bool × State) (digit : UInt8)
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

private theorem applyBoxLineDigit_cand_subset (acc : Bool × State) (digit : UInt8)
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

private theorem solutionFitsState_of_cand_subset (solution : Grid) (prev next : State)
    (hsub : ∀ (d : Fin 9) (c : Fin 81),
      hasCellBit (next.candidates d) c = true → hasCellBit (prev.candidates d) c = true)
    (hfits : SolutionFitsState solution next) :
    SolutionFitsState solution prev := by
  intro cell
  obtain ⟨hd, hc⟩ := hfits cell
  exact ⟨hd, hsub _ cell hc⟩

private theorem extractSolution_fits (state : State)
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
  if st == .contradiction then (.contradiction, prop)
  else
    let dBit : UInt16 := 1 <<< UInt16.ofNat d.val
    if (prop.hiddenDirty &&& dBit) == 0 then (st, prop)
    else
      let propCleared := { prop with hiddenDirty := prop.hiddenDirty &&& (~~~dBit) }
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

def allAssignedVec (a : BandVec) : Bool :=
  ((a ⟨0, by omega⟩ &&& a ⟨1, by omega⟩ &&& a ⟨2, by omega⟩ &&& allBandCells) == allBandCells)

def stepPropagateDirty (prop : PropagateState) : StepStatus × PropagateState :=
  let (nakedSt, nakedProp) := drainNakedSingles prop
  if nakedSt != .done then
    (nakedSt, nakedProp)
  else if allAssignedVec nakedProp.state.assigned then
    (.done, nakedProp)
  else
    let (hiddenSt, hiddenProp) := drainHiddenSingles nakedProp
    if hiddenSt != .done then
      (hiddenSt, hiddenProp)
    else
      let (changed, boxProp) := drainBoxLine hiddenProp
      if changed then (.progress, boxProp) else (.done, boxProp)

def propagateDirtyFuel : Nat → PropagateState → Bool × State
  | 0, prop => (false, prop.state)
  | fuel + 1, prop =>
    match stepPropagateDirty prop with
    | (.progress, nextProp) => propagateDirtyFuel fuel nextProp
    | (.done, nextProp) => (true, nextProp.state)
    | (.contradiction, nextProp) => (false, nextProp.state)

def propagateWithDirty (state : State) (initialDirty : UInt16) : Bool × State :=
  propagateDirtyFuel (progressMeasure state + 1)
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
  by_cases hct : (st == .contradiction) = true
  · simp only [hct, ↓reduceIte]
    have hstC : st = .contradiction := by simpa using hct
    exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by rw [hstC] at h; cases h.1),
      fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hne _ => absurd hstC hne⟩
  · simp only [hct, Bool.false_eq_true, ↓reduceIte]
    by_cases hbit : ((prop.hiddenDirty &&& (1 <<< UInt16.ofNat d.val)) == 0) = true
    · simp only [hbit, ↓reduceIte]
      exact ⟨fun _ _ h => h, Nat.le_refl _, (fun h => by cases h.1; cases h.2),
        fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ hne hf => ⟨hne, hf⟩⟩
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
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
              have : (acc.1 == .contradiction) = true := by simp [ha]
              simp [this] at hp)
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
  | progress =>
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at h1
    by_cases hbit : (prop.hiddenDirty &&& (1 <<< UInt16.ofNat d.val)) = 0
    · simp [hbit] at h1
    · simp only [hbit, ↓reduceIte] at h1
      by_cases hnz : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) = true
      · simp only [hnz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
        generalize List.finRange 81 = cells at h1
        exfalso
        have hne : ∀ (cs : List (Fin 81)) (b : StepStatus × PropagateState), b.1 ≠ .done →
            (cs.foldl (fun x cell =>
              if x.fst = .contradiction then (.contradiction, x.snd)
              else if (!hasCellBit (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) cell) = true then (x.fst, x.snd)
              else if (!hasCellBit (x.snd.state.candidates d) cell) = true then (.contradiction, x.snd)
              else if hasCellBit x.snd.state.assigned cell = true then (x.fst, x.snd)
              else
                if (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).fst = true then
                  (.progress, (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).snd)
                else (.contradiction, (assignDirty x.snd (UInt8.ofNat cell.val) (UInt8.ofNat (d.val + 1))).snd)) b).1 ≠ .done := by
          intro cs; induction cs with
          | nil => intro b hb; exact hb
          | cons c cs' ih =>
            intro b hb; dsimp only [List.foldl]; apply ih
            rcases b with ⟨bs, bp⟩; dsimp only
            split
            · intro h; cases h
            · split
              · exact hb
              · split
                · intro h; cases h
                · split
                  · exact hb
                  · split <;> (intro h; cases h)
        exact hne cells (.progress, _) (fun h => by cases h) h1
      · have hnzf : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned) = false := by
          cases h' : vecNonZero (scanHiddenSinglesForDigit (prop.state.candidates d) prop.state.assigned)
          · rfl
          · exact absurd h' hnz
        simp [hnzf] at h1
  | done =>
    refine ⟨rfl, ?_⟩
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at h1 ⊢
    by_cases hbit : (prop.hiddenDirty &&& (1 <<< UInt16.ofNat d.val)) = 0
    · simp [hbit]
    · simp only [hbit, ↓reduceIte] at h1 ⊢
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

private theorem stepPropagateDirty_props (prop : PropagateState) :
    let res := stepPropagateDirty prop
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

private theorem propagateDirtyFuel_props :
    ∀ (fuel : Nat) (prop : PropagateState),
      let res := propagateDirtyFuel fuel prop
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
    have hs := stepPropagateDirty_props prop
    rcases hse : stepPropagateDirty prop with ⟨st, nextProp⟩
    rw [hse] at hs
    dsimp only at hs
    cases st with
    | progress =>
      have ih := propagateDirtyFuel_props fuel nextProp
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

theorem propagateWithDirty_cand_subset (state : State) (dirty : UInt16) (d : Fin 9) (c : Fin 81)
    (h : hasCellBit ((propagateWithDirty state dirty).2.candidates d) c = true) :
    hasCellBit (state.candidates d) c = true :=
  (propagateDirtyFuel_props (progressMeasure state + 1) _).1 d c h

theorem propagateWithDirty_measure_le (state : State) (dirty : UInt16) :
    progressMeasure (propagateWithDirty state dirty).2 ≤ progressMeasure state :=
  (propagateDirtyFuel_props (progressMeasure state + 1) _).2.1

theorem propagateWithDirty_no_contradiction (state : State) (dirty : UInt16)
    (hok : (propagateWithDirty state dirty).1 = true) :
    hasContradiction (propagateWithDirty state dirty).2 = false :=
  (propagateDirtyFuel_props (progressMeasure state + 1) _).2.2.1 hok

theorem propagateWithDirty_consistent (puzzle : Grid) (state : State) (dirty : UInt16)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state) :
    StateConsistent (propagateWithDirty state dirty).2 ∧
    StateMatchesPuzzle puzzle (propagateWithDirty state dirty).2 :=
  (propagateDirtyFuel_props (progressMeasure state + 1) _).2.2.2.1 puzzle hcons hmatch

theorem propagateWithDirty_preserves (puzzle solution : Grid) (state : State) (dirty : UInt16)
    (hsol : ValidSolution puzzle solution) (hfits : SolutionFitsState solution state) :
    (propagateWithDirty state dirty).1 = true ∧
    SolutionFitsState solution (propagateWithDirty state dirty).2 :=
  (propagateDirtyFuel_props (progressMeasure state + 1)
    { state := state, hiddenDirty := dirty, boxDirty := dirty }).2.2.2.2
    (Nat.lt_succ_self _) puzzle solution hsol hfits

def searchBranch (searchChild : State → List Grid) (state : State) (cell : UInt8) :
    List (Fin 9) → List Grid
  | [] => []
  | d :: rest =>
    let (ok, child) := assignCell state cell (UInt8.ofNat (d.val + 1))
    (if ok then searchChild child else []) ++ searchBranch searchChild state cell rest

def searchFuel : Nat → State → UInt16 → List Grid
  | 0, _, _ => []
  | fuel + 1, state, dirty =>
    let (ok, pState) := propagateWithDirty state dirty
    if !ok then
      []
    else
      let cell := selectBranchCell pState
      if cell == 81 then
        [extractSolution pState]
      else
        searchBranch (fun child => searchFuel fuel child (cellCandidates pState cell))
          pState cell (List.finRange 9)

def searchState (state : State) : List Grid :=
  searchFuel (progressMeasure state + 1) state 0x1FF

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
    ∀ (fuel1 fuel2 : Nat) (state : State) (dirty : UInt16),
      progressMeasure state < fuel1 → progressMeasure state < fuel2 →
      searchFuel fuel1 state dirty = searchFuel fuel2 state dirty
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | fuel1 + 1, fuel2 + 1, state, dirty, h1, h2 => by
    unfold searchFuel
    rcases hp : propagateWithDirty state dirty with ⟨ok, pState⟩
    cases ok with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h81 : (selectBranchCell pState == 81) = true
      · simp [h81]
      · simp only [h81, Bool.false_eq_true, ↓reduceIte]
        have hpmLe : progressMeasure pState ≤ progressMeasure state := by
          have := propagateWithDirty_measure_le state dirty
          rw [hp] at this; exact this
        have hlt81 : (selectBranchCell pState).toNat < 81 := by
          have hle := selectBranchCell_le pState
          have hne : (selectBranchCell pState).toNat ≠ 81 := by
            intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
          omega
        let cellFin : Fin 81 := ⟨(selectBranchCell pState).toNat, hlt81⟩
        have hcellByte : UInt8.ofNat cellFin.val = selectBranchCell pState := by
          apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
        have hunass : hasCellBit pState.assigned cellFin = false :=
          selectBranchCell_unassigned pState hlt81
        apply searchBranch_congr
        intro d _ hok
        rw [← hcellByte] at hok ⊢
        have hlt := assignCell_measure_lt pState cellFin (UInt8.ofNat (d.val + 1)) hunass hok
        exact searchFuel_eq_of_gt fuel1 fuel2 _ _ (by omega) (by omega)

theorem searchState_unfold (state : State) :
    searchState state =
      let (ok, pState) := propagateWithDirty state 0x1FF
      if !ok then
        []
      else
        let cell := selectBranchCell pState
        if cell == 81 then
          [extractSolution pState]
        else
          searchBranch (fun child => searchFuel (progressMeasure child + 1) child (cellCandidates pState cell))
            pState cell (List.finRange 9) := by
  unfold searchState
  rw [searchFuel]
  rcases hp : propagateWithDirty state 0x1FF with ⟨ok, pState⟩
  cases ok with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h81 : (selectBranchCell pState == 81) = true
    · simp [h81]
    · simp only [h81, Bool.false_eq_true, ↓reduceIte]
      have hpmLe : progressMeasure pState ≤ progressMeasure state := by
        have := propagateWithDirty_measure_le state 0x1FF
        rw [hp] at this; exact this
      have hlt81 : (selectBranchCell pState).toNat < 81 := by
        have hle := selectBranchCell_le pState
        have hne : (selectBranchCell pState).toNat ≠ 81 := by
          intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
        omega
      let cellFin : Fin 81 := ⟨(selectBranchCell pState).toNat, hlt81⟩
      have hcellByte : UInt8.ofNat cellFin.val = selectBranchCell pState := by
        apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
      have hunass : hasCellBit pState.assigned cellFin = false :=
        selectBranchCell_unassigned pState hlt81
      apply searchBranch_congr
      intro d _ hok
      rw [← hcellByte] at hok ⊢
      have hlt := assignCell_measure_lt pState cellFin (UInt8.ofNat (d.val + 1)) hunass hok
      exact searchFuel_eq_of_gt (progressMeasure state) _ _ _ (by omega) (by omega)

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
    ∀ (fuel : Nat) (state : State) (dirty : UInt16),
      StateConsistent state → StateMatchesPuzzle puzzle state →
      ∀ sol ∈ searchFuel fuel state dirty, ValidSolution puzzle sol ∧ SolutionFitsState sol state
  | 0, _, _, _, _, _, hmem => by simp [searchFuel] at hmem
  | fuel + 1, state, dirty, hcons, hmatch, sol, hmem => by
    unfold searchFuel at hmem
    rcases hp : propagateWithDirty state dirty with ⟨ok, pState⟩
    rw [hp] at hmem
    cases ok with
    | false => simp at hmem
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
      have hpCons := propagateWithDirty_consistent puzzle state dirty hcons hmatch
      rw [hp] at hpCons
      have hpSub : ∀ (d : Fin 9) (c : Fin 81),
          hasCellBit (pState.candidates d) c = true → hasCellBit (state.candidates d) c = true := by
        intro d c hc; have := propagateWithDirty_cand_subset state dirty d c; rw [hp] at this; exact this hc
      by_cases h81 : (selectBranchCell pState == 81) = true
      · simp only [h81, ↓reduceIte, List.mem_singleton] at hmem
        subst hmem
        have hEq81 : selectBranchCell pState = 81 := by simpa using h81
        have hall : AllAssigned pState := (selectBranchCell_eq_81_iff_allAssigned pState).mp hEq81
        have hno : hasContradiction pState = false := by
          have := propagateWithDirty_no_contradiction state dirty (by rw [hp]); rw [hp] at this; exact this
        refine ⟨extractSolution_valid puzzle pState hpCons.1 hpCons.2 hall hno, ?_⟩
        exact solutionFitsState_of_cand_subset _ state pState hpSub
          (extractSolution_fits pState hpCons.1 hall hno)
      · simp only [h81, Bool.false_eq_true, ↓reduceIte] at hmem
        rw [searchBranch_mem_iff] at hmem
        obtain ⟨d, _, _, hchildMem⟩ := hmem
        have hcCons := assignCell_consistent pState (selectBranchCell pState) (UInt8.ofNat (d.val + 1)) hpCons.1
        have hcMatch := assignCell_matchesPuzzle puzzle pState (selectBranchCell pState) (UInt8.ofNat (d.val + 1)) hpCons.2
        have ⟨hvalid, hfitsChild⟩ := searchFuel_sound puzzle fuel _ _ hcCons hcMatch sol hchildMem
        refine ⟨hvalid, ?_⟩
        exact solutionFitsState_of_cand_subset sol state pState hpSub
          (solutionFitsState_of_cand_subset sol pState _
            (assignCell_cand_subset pState (selectBranchCell pState) (UInt8.ofNat (d.val + 1))) hfitsChild)

theorem searchState_sound (puzzle : Grid) (state : State)
    (hcons : StateConsistent state) (hmatch : StateMatchesPuzzle puzzle state)
    (sol : Grid) (hmem : sol ∈ searchState state) :
    ValidSolution puzzle sol ∧ SolutionFitsState sol state :=
  searchFuel_sound puzzle (progressMeasure state + 1) state 0x1FF hcons hmatch sol hmem

private theorem searchFuel_complete (puzzle solution : Grid) (hsol : ValidSolution puzzle solution) :
    ∀ (fuel : Nat) (state : State) (dirty : UInt16),
      progressMeasure state < fuel →
      StateConsistent state →
      SolutionFitsState solution state →
      solution ∈ searchFuel fuel state dirty
  | 0, _, _, hfuel, _, _ => by omega
  | fuel + 1, state, dirty, hfuel, hcons, hfits => by
    unfold searchFuel
    have hp := propagateWithDirty_preserves puzzle solution state dirty hsol hfits
    rcases hpeq : propagateWithDirty state dirty with ⟨ok, pState⟩
    rw [hpeq] at hp
    dsimp only at hp
    have hok : ok = true := hp.1
    subst hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpCons : StateConsistent pState := by
      have hc := (propagateWithDirty_consistent (fun _ => 0) state dirty hcons (fun _ h => absurd rfl h)).1
      rw [hpeq] at hc; exact hc
    by_cases h81 : (selectBranchCell pState == 81) = true
    · simp only [h81, ↓reduceIte, List.mem_singleton]
      have hEq81 : selectBranchCell pState = 81 := by simpa using h81
      have hall : AllAssigned pState := (selectBranchCell_eq_81_iff_allAssigned pState).mp hEq81
      exact (extractSolution_eq_of_fits solution pState hpCons hall hp.2).symm
    · simp only [h81, Bool.false_eq_true, ↓reduceIte]
      rw [searchBranch_mem_iff]
      have hlt81 : (selectBranchCell pState).toNat < 81 := by
        have hle := selectBranchCell_le pState
        have hne : (selectBranchCell pState).toNat ≠ 81 := by
          intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
        omega
      let cellFin : Fin 81 := ⟨(selectBranchCell pState).toNat, hlt81⟩
      have hcellByte : UInt8.ofNat cellFin.val = selectBranchCell pState := by
        apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
      have hunass : hasCellBit pState.assigned cellFin = false :=
        selectBranchCell_unassigned pState hlt81
      obtain ⟨hdig, _⟩ := hp.2 cellFin
      let d : Fin 9 := ⟨(solution cellFin).toNat - 1, by omega⟩
      have hdEq : UInt8.ofNat (d.val + 1) = solution cellFin := by
        apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [d]; omega
      have ha := assignCell_preserves puzzle solution pState cellFin hsol hp.2
      rw [hcellByte, ← hdEq] at ha
      have hpmLe : progressMeasure pState ≤ progressMeasure state := by
        have := propagateWithDirty_measure_le state dirty; rw [hpeq] at this; exact this
      have hpmLt : progressMeasure (assignCell pState (selectBranchCell pState) (UInt8.ofNat (d.val + 1))).2 <
          progressMeasure pState := by
        rw [← hcellByte]
        exact assignCell_measure_lt pState cellFin (UInt8.ofNat (d.val + 1)) hunass (by rw [hcellByte]; exact ha.1)
      refine ⟨d, List.mem_finRange d, ha.1, ?_⟩
      exact searchFuel_complete puzzle solution hsol fuel _ _ (by omega)
        (assignCell_consistent pState _ _ hpCons) ha.2

theorem searchState_complete (puzzle solution : Grid) (state : State)
    (hsol : ValidSolution puzzle solution) (hcons : StateConsistent state)
    (hfits : SolutionFitsState solution state) :
    solution ∈ searchState state :=
  searchFuel_complete puzzle solution hsol (progressMeasure state + 1) state 0x1FF (by omega) hcons hfits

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
    ∀ (fuel : Nat) (state : State) (dirty : UInt16),
      StateConsistent state → StateMatchesPuzzle puzzle state →
      (searchFuel fuel state dirty).Nodup
  | 0, _, _, _, _ => by simp [searchFuel]
  | fuel + 1, state, dirty, hcons, hmatch => by
    unfold searchFuel
    rcases hp : propagateWithDirty state dirty with ⟨ok, pState⟩
    cases ok with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hpCons := propagateWithDirty_consistent puzzle state dirty hcons hmatch
      rw [hp] at hpCons
      by_cases h81 : (selectBranchCell pState == 81) = true
      · simp [h81]
      · simp only [h81, Bool.false_eq_true, ↓reduceIte]
        have hlt81 : (selectBranchCell pState).toNat < 81 := by
          have hle := selectBranchCell_le pState
          have hne : (selectBranchCell pState).toNat ≠ 81 := by
            intro heq; apply h81; simp only [beq_iff_eq]; exact uint8_eq_of_toNat heq
          omega
        let cellFin : Fin 81 := ⟨(selectBranchCell pState).toNat, hlt81⟩
        have hcellByte : UInt8.ofNat cellFin.val = selectBranchCell pState := by
          apply uint8_eq_of_toNat; rw [UInt8.toNat_ofNat']; dsimp [cellFin]; omega
        suffices hbranch : ∀ (ds : List (Fin 9)), ds.Nodup →
            (searchBranch (fun child => searchFuel fuel child (cellCandidates pState (selectBranchCell pState)))
              pState (selectBranchCell pState) ds).Nodup by
          exact hbranch (List.finRange 9) (List.nodup_finRange 9)
        intro ds hnd
        induction ds with
        | nil => simp [searchBranch]
        | cons d rest ih =>
          have ⟨hdNotMem, hndRest⟩ := List.nodup_cons.mp hnd
          unfold searchBranch
          rcases ha : assignCell pState (selectBranchCell pState) (UInt8.ofNat (d.val + 1)) with ⟨aok, child⟩
          cases aok with
          | false => simp [ih hndRest]
          | true =>
            simp only [↓reduceIte]
            rw [List.nodup_append]
            have hcCons : StateConsistent child := by
              have h := assignCell_consistent pState (selectBranchCell pState) (UInt8.ofNat (d.val + 1)) hpCons.1
              rw [ha] at h; exact h
            have hcMatch : StateMatchesPuzzle puzzle child := by
              have h := assignCell_matchesPuzzle puzzle pState (selectBranchCell pState) (UInt8.ofNat (d.val + 1)) hpCons.2
              rw [ha] at h; exact h
            refine ⟨searchFuel_nodup puzzle fuel child _ hcCons hcMatch, ih hndRest, ?_⟩
            intro sol1 h1 sol2 h2 heq
            subst heq
            rw [searchBranch_mem_iff] at h2
            obtain ⟨d2, hd2Mem, ha2Ok, h2Mem⟩ := h2
            have hfits1 := (searchFuel_sound puzzle fuel child _ hcCons hcMatch sol1 h1).2
            have hc2Cons := assignCell_consistent pState (selectBranchCell pState) (UInt8.ofNat (d2.val + 1)) hpCons.1
            have hc2Match := assignCell_matchesPuzzle puzzle pState (selectBranchCell pState) (UInt8.ofNat (d2.val + 1)) hpCons.2
            have hfits2 := (searchFuel_sound puzzle fuel _ _ hc2Cons hc2Match sol1 h2Mem).2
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
  searchFuel_nodup puzzle (progressMeasure state + 1) state 0x1FF hcons hmatch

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
