import RationalScreen

def rationalIntervalCovers (a b : ℕ) (z : ℕ × ℕ × ℚ × ℚ) : Prop :=
  let p := z.1
  let s := z.2.1
  let lo := z.2.2.1
  let hi := z.2.2.2
  let T := (p : ℚ)/2
  ⌈((b : ℚ)*lo-(a : ℚ)*(T-(s : ℚ)))/T⌉ ≤ ⌊((b : ℚ)*hi-(a : ℚ)*s)/T⌋

instance (a b : ℕ) (z : ℕ × ℕ × ℚ × ℚ) : Decidable (rationalIntervalCovers a b z) := by
  unfold rationalIntervalCovers
  infer_instance

theorem rationalIntervalCovers_cast (a b : ℕ) (z : ℕ × ℕ × ℚ × ℚ) :
    rationalIntervalCovers a b z ↔ ramseyRationalCovered a b z.1 z.2.1
      (z.2.2.1 : ℝ) (z.2.2.2 : ℝ) := by
  let T := (z.1 : ℚ)/2
  let L := ((b : ℚ)*z.2.2.1-(a : ℚ)*(T-(z.2.1 : ℚ)))/T
  let H := ((b : ℚ)*z.2.2.2-(a : ℚ)*z.2.1)/T
  calc
    rationalIntervalCovers a b z ↔ ⌈(L : ℝ)⌉ ≤ ⌊(H : ℝ)⌋ := by
      rw [Rat.ceil_cast, Rat.floor_cast]
      rfl
    _ ↔ _ := by
      simp only [L,H,T,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat]
      rfl

def rationalUncoveredPairs (intervals : Finset (ℕ × ℕ × ℚ × ℚ)) : Finset (ℕ × ℕ) :=
  ramseyTwentyOneRemainingPairs.filter (fun q =>
    ¬ ∃ z ∈ intervals, rationalIntervalCovers q.1 q.2 z)

private theorem coverage_image_iff (intervals : Finset (ℕ × ℕ × ℚ × ℚ))
    (q : ℕ × ℕ) :
    (∃ (p s : ℕ) (lo hi : ℝ),
      (p,s,lo,hi) ∈ intervals.image castScreenInterval ∧
      ramseyRationalCovered q.1 q.2 p s lo hi) ↔
    ∃ z ∈ intervals, rationalIntervalCovers q.1 q.2 z := by
  constructor
  · rintro ⟨p, s, lo, hi, hm, hcov⟩
    obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hm
    refine ⟨z, hz, (rationalIntervalCovers_cast _ _ _).mpr ?_⟩
    change ramseyRationalCovered q.1 q.2 (castScreenInterval z).1
      (castScreenInterval z).2.1 (castScreenInterval z).2.2.1 (castScreenInterval z).2.2.2
    rwa [h]
  · rintro ⟨z, hz, hcov⟩
    exact ⟨z.1, z.2.1, (z.2.2.1 : ℝ), (z.2.2.2 : ℝ),
      Finset.mem_image_of_mem _ hz, (rationalIntervalCovers_cast _ _ _).mp hcov⟩

open Classical in
private theorem filter_image_coverage (candidates : Finset (ℕ × ℕ))
    (intervals : Finset (ℕ × ℕ × ℚ × ℚ)) :
    candidates.filter (fun q => ¬ ∃ (p s : ℕ) (lo hi : ℝ),
      (p,s,lo,hi) ∈ intervals.image castScreenInterval ∧
      ramseyRationalCovered q.1 q.2 p s lo hi) =
    candidates.filter (fun q => ¬ ∃ z ∈ intervals, rationalIntervalCovers q.1 q.2 z) := by
  apply Finset.filter_congr
  intro q _
  exact not_congr (coverage_image_iff intervals q)

theorem twentyOneFinite_of_rational_certificates
    (intervals : Finset (ℕ × ℕ × ℚ × ℚ))
    (screen : intervals.image castScreenInterval = ramseyTwentyOneScreenIntervals)
    (screenCount : intervals.card = 728)
    (uncovered : rationalUncoveredPairs intervals =
      {(1,4),(1,8),(1,9),(1,10),(2,11),(2,15),(2,23),(3,4)}) :
    ramseyTwentyOneFiniteVerification := by
  classical
  unfold ramseyTwentyOneFiniteVerification
  refine ⟨twentyOne_remaining_pair_count, ?_, ?_⟩
  · rwa [← screen, Finset.card_image_of_injective _ castScreenInterval_injective]
  · rw [← screen, filter_image_coverage]
    exact uncovered
