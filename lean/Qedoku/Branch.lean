import Qedoku.NakedSingles

namespace Qedoku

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

def bivalueCellScore (state : State) (bivalue : BandVec) (cell : Fin 81) (d0 d1 : Fin 9) : UInt8 :=
  let c01 := bandVecOr (state.candidates d0) (state.candidates d1)
  let peers := bandVecAnd c01 (bandVecNot (peerClearMask cell))
  let trig := bandVecAnd peers bivalue
  let trigCount := popcount32 (trig ⟨0, by omega⟩) + popcount32 (trig ⟨1, by omega⟩) +
    popcount32 (trig ⟨2, by omega⟩)
  let peerCount := popcount32 (peers ⟨0, by omega⟩) + popcount32 (peers ⟨1, by omega⟩) +
    popcount32 (peers ⟨2, by omega⟩)
  trigCount * 3 + peerCount

def stepSelectBivalueBand (acc : UInt32 × UInt8 × UInt8) (state : State) (bivalue : BandVec)
    (band : UInt8) : Bool × UInt32 × UInt8 × UInt8 :=
  let (mask, bestCell, bestScore) := acc
  let m := mask &&& allBandCells
  if m == 0 || band >= 3 then
    (false, mask, bestCell, bestScore)
  else
    let bit := ctz27 m
    let nextMask := m &&& (m - 1)
    let cell := band * 27 + bit
    if hlt : cell.toNat < 81 then
      let cands := cellCandidates state cell
      let rem := cands &&& (cands - 1)
      if cands == 0 || rem == 0 then
        (true, nextMask, bestCell, bestScore)
      else
        let d0 := ctz16 cands
        let d1 := ctz16 rem
        if hd : d0.toNat < 9 ∧ d1.toNat < 9 then
          let score := bivalueCellScore state bivalue ⟨cell.toNat, hlt⟩ ⟨d0.toNat, hd.1⟩ ⟨d1.toNat, hd.2⟩
          if score > bestScore then
            (true, nextMask, cell, score)
          else
            (true, nextMask, bestCell, bestScore)
        else
          (true, nextMask, bestCell, bestScore)
    else
      (false, nextMask, bestCell, bestScore)

def selectBivalueBand (best : UInt8 × UInt8) (state : State) (bivalue : BandVec) (band : UInt8)
    (initMask : UInt32) : UInt8 × UInt8 :=
  let m0 := initMask &&& allBandCells
  let step : Bool × UInt32 × UInt8 × UInt8 → Nat → Bool × UInt32 × UInt8 × UInt8 :=
    fun (cont, mask, curCell, curScore) _ =>
      if !cont then (false, mask, curCell, curScore)
      else stepSelectBivalueBand (mask, curCell, curScore) state bivalue band
  let (_, _, finalCell, finalScore) :=
    (List.range 3).foldl step (m0 != 0, m0, best.1, best.2)
  (finalCell, finalScore)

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
  let bivalue := scanBivalue state
  let hasBivalue := vecNonZero bivalue
  let minMask := if hasBivalue then bivalue else scanMinCandidates state
  let first := findFirstCell minMask
  if first == 81 then 81
  else
    let b0 := minMask ⟨0, by omega⟩ &&& allBandCells
    let b1 := minMask ⟨1, by omega⟩ &&& allBandCells
    let b2 := minMask ⟨2, by omega⟩ &&& allBandCells
    let total : UInt32 :=
      (popcount32 b0).toUInt32 + (popcount32 b1).toUInt32 + (popcount32 b2).toUInt32
    if total == 1 then first
    else if hasBivalue then
      let best0 := selectBivalueBand (first, 0) state bivalue 0 b0
      let best1 := selectBivalueBand best0 state bivalue 1 b1
      (selectBivalueBand best1 state bivalue 2 b2).1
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

theorem scanBivalue_unassigned (state : State) (cell : Fin 81)
    (h : hasCellBit (scanBivalue state) cell = true) :
    hasCellBit state.assigned cell = false := by
  unfold scanBivalue hasCellBit bandVecAnd bandVecNot at h
  have hlt32 : cellBitPos cell < 32 := by unfold cellBitPos; omega
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_not, BitVec.getLsbD_not,
    decide_eq_true hlt32, Bool.and_eq_true, Bool.true_and] at h
  simpa [hasCellBit] using h.1.2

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

private theorem selectBivalueBand_preserves (minMask : BandVec) (state : State) (bivalue : BandVec)
    (b : Fin 3) (best : UInt8 × UInt8) (initMask : UInt32)
    (hinit : ∃ h : best.1.toNat < 81, hasCellBit minMask ⟨best.1.toNat, h⟩ = true)
    (hmask : ∀ k < 27, (initMask &&& allBandCells).toBitVec.getLsbD k = true →
      (minMask ⟨b.val, by omega⟩).toBitVec.getLsbD k = true) :
    let res := selectBivalueBand best state bivalue (UInt8.ofNat b.val) initMask
    ∃ h : res.1.toNat < 81, hasCellBit minMask ⟨res.1.toNat, h⟩ = true := by
  have hInv : ∀ (ns : List Nat) (st : Bool × UInt32 × UInt8 × UInt8),
      (∃ h : st.2.2.1.toNat < 81, hasCellBit minMask ⟨st.2.2.1.toNat, h⟩ = true) →
      (∀ k < 27, (st.2.1 &&& allBandCells).toBitVec.getLsbD k = true →
        (minMask ⟨b.val, by omega⟩).toBitVec.getLsbD k = true) →
      let res := ns.foldl
        (fun (cont, mask, curCell, curScore) _ =>
          if !cont then (false, mask, curCell, curScore)
          else stepSelectBivalueBand (mask, curCell, curScore) state bivalue (UInt8.ofNat b.val))
        st
      ∃ h : res.2.2.1.toNat < 81, hasCellBit minMask ⟨res.2.2.1.toNat, h⟩ = true := by
    intro ns
    induction ns with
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
        dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stepSelectBivalueBand]
        by_cases hstop : ((mask &&& allBandCells) == 0 || (UInt8.ofNat b.val >= 3)) = true
        · simp only [hstop, ↓reduceIte]
          exact ih (false, mask, bc, bs) hbc hsub
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
          have hne0 : mask &&& allBandCells ≠ 0 := by
            intro hz
            have : ((mask &&& allBandCells) == 0 || (UInt8.ofNat b.val >= 3)) = true := by
              simp [hz]
            exact hstop this
          have hctz := ctz27_spec mask hne0
          have hsubNext : ∀ k < 27,
              (((mask &&& allBandCells) &&& ((mask &&& allBandCells) - 1)) &&& allBandCells).toBitVec.getLsbD k = true →
              (minMask ⟨b.val, by omega⟩).toBitVec.getLsbD k = true := by
            intro k hk hbit
            simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hbit
            exact hsub k hk (by simpa [UInt32.toBitVec_and, BitVec.getLsbD_and] using hbit.1.1)
          have hcellEq : (UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)).toNat =
              27 * b.val + (ctz27 (mask &&& allBandCells)).toNat := by
            rw [UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_ofNat']
            have h27 : (27 : UInt8).toNat = 27 := by decide
            rw [h27]
            have := hctz.1
            omega
          have hcellLt : (UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)).toNat < 81 := by
            have := hctz.1; omega
          have hcellBit : hasCellBit minMask
              ⟨(UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)).toNat, hcellLt⟩ = true := by
            unfold hasCellBit
            have hband : cellBand ⟨(UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)).toNat, hcellLt⟩ =
                ⟨b.val, by omega⟩ := by
              ext; dsimp [cellBand]; have := hctz.1; omega
            have hpos : cellBitPos ⟨(UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)).toNat, hcellLt⟩ =
                (ctz27 (mask &&& allBandCells)).toNat := by
              unfold cellBitPos; dsimp only; have := hctz.1; omega
            rw [hband, hpos]
            apply hsub _ hctz.1
            rw [UInt32.toBitVec_and, BitVec.getLsbD_and,
              allBandCells_getLsbD ⟨(ctz27 (mask &&& allBandCells)).toNat, hctz.1⟩, Bool.and_true]
            exact hctz.2
          simp only [hcellLt, ↓reduceDIte]
          by_cases hrem : ((cellCandidates state (UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)) == 0) ||
              ((cellCandidates state (UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)) &&&
                (cellCandidates state (UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)) - 1)) == 0)) = true
          · simp only [hrem, ↓reduceIte]
            exact ih _ hbc hsubNext
          · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
            by_cases hd : (ctz16 (cellCandidates state (UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)))).toNat < 9 ∧
                (ctz16 (cellCandidates state (UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)) &&&
                  (cellCandidates state (UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)) - 1))).toNat < 9
            · simp only [hd]
              by_cases hgt : bivalueCellScore state bivalue
                  ⟨(UInt8.ofNat b.val * 27 + ctz27 (mask &&& allBandCells)).toNat, hcellLt⟩
                  ⟨_, hd.1⟩ ⟨_, hd.2⟩ > bs
              · simp only [hgt, ↓reduceIte]
                exact ih _ ⟨hcellLt, hcellBit⟩ hsubNext
              · simp only [hgt, ↓reduceIte]
                exact ih _ hbc hsubNext
            · simp only [hd, ↓reduceDIte]
              exact ih _ hbc hsubNext
  unfold selectBivalueBand
  apply hInv (List.range 3)
  · exact hinit
  · intro k hk hbit
    apply hmask k hk
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hbit ⊢
    exact hbit.1

private theorem selectBranchCell_spec (state : State) :
    let minMask := if vecNonZero (scanBivalue state) then scanBivalue state else scanMinCandidates state
    (findFirstCell minMask = 81 ∧ selectBranchCell state = 81) ∨
    (∃ h : (selectBranchCell state).toNat < 81,
      hasCellBit minMask ⟨(selectBranchCell state).toNat, h⟩ = true) := by
  dsimp only
  unfold selectBranchCell
  dsimp only
  generalize (if vecNonZero (scanBivalue state) = true then scanBivalue state else scanMinCandidates state) = minMask
  by_cases h81 : findFirstCell minMask = 81
  · left
    exact ⟨h81, by simp [h81]⟩
  · right
    have hbeq : (findFirstCell minMask == 81) = false := beq_false_of_ne h81
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hle := findFirstCell_le minMask
    have hne : (findFirstCell minMask).toNat ≠ 81 := by
      intro heq; apply h81; exact uint8_eq_of_toNat heq
    have hlt : (findFirstCell minMask).toNat < 81 := by omega
    have hfirst : ∃ h : (findFirstCell minMask).toNat < 81,
        hasCellBit minMask ⟨(findFirstCell minMask).toNat, h⟩ = true :=
      ⟨hlt, findFirstCell_spec minMask hlt⟩
    have hsubBand : ∀ (b : Fin 3) (k : Nat), k < 27 →
        (((minMask ⟨b.val, by omega⟩ &&& allBandCells) &&& allBandCells).toBitVec.getLsbD k = true) →
        (minMask ⟨b.val, by omega⟩).toBitVec.getLsbD k = true := by
      intro b k _ hb
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hb
      exact hb.1.1
    split
    · exact hfirst
    · split
      · have h0 := selectBivalueBand_preserves minMask state (scanBivalue state) ⟨0, by omega⟩
          (findFirstCell minMask, 0) (minMask ⟨0, by omega⟩ &&& allBandCells) hfirst (hsubBand ⟨0, by omega⟩)
        have h1 := selectBivalueBand_preserves minMask state (scanBivalue state) ⟨1, by omega⟩
          _ (minMask ⟨1, by omega⟩ &&& allBandCells) h0 (hsubBand ⟨1, by omega⟩)
        exact selectBivalueBand_preserves minMask state (scanBivalue state) ⟨2, by omega⟩
          _ (minMask ⟨2, by omega⟩ &&& allBandCells) h1 (hsubBand ⟨2, by omega⟩)
      · have h0 := selectBranchBand_preserves minMask
          (bandVecAnd (bandVecNot state.assigned) allCellsMask) ⟨0, by omega⟩
          (findFirstCell minMask, 0)
          (minMask ⟨0, by omega⟩ &&& allBandCells) hfirst (hsubBand ⟨0, by omega⟩)
        have h1 := selectBranchBand_preserves minMask
          (bandVecAnd (bandVecNot state.assigned) allCellsMask) ⟨1, by omega⟩
          _ (minMask ⟨1, by omega⟩ &&& allBandCells) h0 (hsubBand ⟨1, by omega⟩)
        exact selectBranchBand_preserves minMask
          (bandVecAnd (bandVecNot state.assigned) allCellsMask) ⟨2, by omega⟩
          _ (minMask ⟨2, by omega⟩ &&& allBandCells) h1 (hsubBand ⟨2, by omega⟩)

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
  · by_cases hb : vecNonZero (scanBivalue state) = true
    · simp only [hb, ↓reduceIte] at hbit
      exact scanBivalue_unassigned state ⟨(selectBranchCell state).toNat, h⟩ hbit
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbit
      exact scanMinCandidates_unassigned state ⟨(selectBranchCell state).toNat, h⟩ hbit

theorem selectBranchCell_eq_81_iff_allAssigned (state : State) :
    selectBranchCell state = 81 ↔ AllAssigned state := by
  constructor
  · intro h81 cell
    cases hc : hasCellBit state.assigned cell with
    | true => rfl
    | false =>
      exfalso
      have hlt : (findFirstCell
          (if vecNonZero (scanBivalue state) then scanBivalue state else scanMinCandidates state)).toNat < 81 := by
        by_cases hb : vecNonZero (scanBivalue state) = true
        · simp only [hb, ↓reduceIte]
          have hbv : vecNonZero (bandVecAnd
              (bandVecAnd (bandVecAnd (candidateCounts state.candidates).2.1
                (bandVecNot (candidateCounts state.candidates).2.2)) (bandVecNot state.assigned))
              allCellsMask) = true := hb
          obtain ⟨c, hc'⟩ := exists_cell_of_vecNonZero_and_allCellsMask _ hbv
          have hcb : hasCellBit (scanBivalue state) c = true := by
            unfold scanBivalue hasCellBit bandVecAnd allCellsMask
            have hlt3 : (cellBand c).val < 3 := by dsimp [cellBand]; omega
            have hlt27 : cellBitPos c < 27 := by unfold cellBitPos; omega
            simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, hlt3, ↓reduceIte,
              allBandCells_getLsbD ⟨cellBitPos c, hlt27⟩, Bool.and_true]
            unfold hasCellBit bandVecAnd at hc'
            simpa [UInt32.toBitVec_and, BitVec.getLsbD_and] using hc'
          exact findFirstCell_lt_81_of_hasCellBit (scanBivalue state) c hcb
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨c, hc'⟩ := pickMinMask_exists state _ cell hc
          exact findFirstCell_lt_81_of_hasCellBit (scanMinCandidates state) c hc'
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

def selectBranchCellFor (minBoxUnassigned : UInt8) (state : State) : UInt8 :=
  if minBoxUnassigned == 81 then
    let bivalue := scanBivalue state
    if vecNonZero bivalue then findFirstCell bivalue else selectBranchCell state
  else
    selectBranchCell state

theorem selectBranchCellFor_le (minBoxUnassigned : UInt8) (state : State) :
    (selectBranchCellFor minBoxUnassigned state).toNat ≤ 81 := by
  unfold selectBranchCellFor
  by_cases hm : (minBoxUnassigned == 81) = true
  · simp only [hm, ↓reduceIte]
    by_cases hb : vecNonZero (scanBivalue state) = true
    · simp only [hb, ↓reduceIte]; exact findFirstCell_le (scanBivalue state)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact selectBranchCell_le state
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact selectBranchCell_le state

theorem selectBranchCellFor_unassigned (minBoxUnassigned : UInt8) (state : State)
    (h : (selectBranchCellFor minBoxUnassigned state).toNat < 81) :
    hasCellBit state.assigned ⟨(selectBranchCellFor minBoxUnassigned state).toNat, h⟩ = false := by
  unfold selectBranchCellFor at h ⊢
  by_cases hm : (minBoxUnassigned == 81) = true
  · simp only [hm, ↓reduceIte] at h ⊢
    by_cases hb : vecNonZero (scanBivalue state) = true
    · simp only [hb, ↓reduceIte] at h ⊢
      exact scanBivalue_unassigned state _ (findFirstCell_spec (scanBivalue state) h)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact selectBranchCell_unassigned state h
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact selectBranchCell_unassigned state h

theorem selectBranchCellFor_eq_81_iff_allAssigned (minBoxUnassigned : UInt8) (state : State) :
    selectBranchCellFor minBoxUnassigned state = 81 ↔ AllAssigned state := by
  constructor
  · intro h81
    unfold selectBranchCellFor at h81
    by_cases hm : (minBoxUnassigned == 81) = true
    · simp only [hm, ↓reduceIte] at h81
      by_cases hb : vecNonZero (scanBivalue state) = true
      · simp only [hb, ↓reduceIte] at h81
        exfalso
        have hbv : vecNonZero (bandVecAnd
            (bandVecAnd (bandVecAnd (candidateCounts state.candidates).2.1
              (bandVecNot (candidateCounts state.candidates).2.2)) (bandVecNot state.assigned))
            allCellsMask) = true := hb
        obtain ⟨c, hc'⟩ := exists_cell_of_vecNonZero_and_allCellsMask _ hbv
        have hcb : hasCellBit (scanBivalue state) c = true := by
          unfold scanBivalue hasCellBit bandVecAnd allCellsMask
          have hlt3 : (cellBand c).val < 3 := by dsimp [cellBand]; omega
          have hlt27 : cellBitPos c < 27 := by unfold cellBitPos; omega
          simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, hlt3, ↓reduceIte,
            allBandCells_getLsbD ⟨cellBitPos c, hlt27⟩, Bool.and_true]
          unfold hasCellBit bandVecAnd at hc'
          simpa [UInt32.toBitVec_and, BitVec.getLsbD_and] using hc'
        have hlt := findFirstCell_lt_81_of_hasCellBit (scanBivalue state) c hcb
        have h81n : (81 : UInt8).toNat = 81 := by decide
        rw [h81] at hlt; omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h81
        exact (selectBranchCell_eq_81_iff_allAssigned state).mp h81
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h81
      exact (selectBranchCell_eq_81_iff_allAssigned state).mp h81
  · intro hall
    by_cases h81 : selectBranchCellFor minBoxUnassigned state = 81
    · exact h81
    · exfalso
      have hle := selectBranchCellFor_le minBoxUnassigned state
      have hne : (selectBranchCellFor minBoxUnassigned state).toNat ≠ 81 := by
        intro heq; apply h81; exact uint8_eq_of_toNat heq
      have hlt : (selectBranchCellFor minBoxUnassigned state).toNat < 81 := by omega
      have hf := selectBranchCellFor_unassigned minBoxUnassigned state hlt
      have ht := hall ⟨(selectBranchCellFor minBoxUnassigned state).toNat, hlt⟩
      rw [ht] at hf; cases hf

end Qedoku
