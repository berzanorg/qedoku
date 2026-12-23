import Qedoku.Validate

namespace Qedoku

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

theorem allBandCells_getLsbD (bit : Fin 27) :
    allBandCells.toBitVec.getLsbD bit.val = true := by
  revert bit; decide

theorem shiftOne32_getLsbD (pos bit : Fin 27) :
    ((1 : UInt32) <<< UInt32.ofNat pos.val).toBitVec.getLsbD bit.val = decide (bit = pos) := by
  revert pos bit; decide

theorem cellMask_hasCellBit (a b : Fin 81) :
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

theorem peerClearMask_hasCellBit (a b : Fin 81) :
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

theorem vecNonZero_of_hasCellBit (v : BandVec) (cell : Fin 81)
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

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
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

theorem validSolution_peers_ne (puzzle solution : Grid)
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

end Qedoku
