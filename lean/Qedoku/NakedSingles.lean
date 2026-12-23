import Qedoku.Bitboard

namespace Qedoku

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

theorem allBandCells_getLsbD_iff (bit : Fin 32) :
    allBandCells.toBitVec.getLsbD bit.val = decide (bit.val < 27) := by
  revert bit; decide

theorem foldl_scanStep_one (ds : List (Fin 9)) (c : Fin 9 → BandVec)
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

theorem ctz27_spec (x : UInt32) (hx : x &&& allBandCells ≠ 0) :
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

theorem findFirstCell_spec (mask : BandVec)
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

theorem findFirstCell_le (mask : BandVec) :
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

theorem cellCandidates_hasBit (state : State) (cell : Fin 81) (bit : Fin 16) :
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

theorem ctz16_spec (x : UInt16) (hx : x ≠ 0) :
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

theorem exists_cell_of_vecNonZero_and_allCellsMask (v : BandVec)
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

end Qedoku
