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

end Qedoku
