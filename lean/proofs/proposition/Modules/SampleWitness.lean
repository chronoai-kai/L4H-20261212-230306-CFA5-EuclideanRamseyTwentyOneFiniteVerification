import ScaledMaximum

def scaledGapAt (p j : ℕ) (beta : ℤ) : ℤ :=
  intGap (p * maximumGapScale : ℕ) 21 (j * (maximumGapScale / 10) : ℕ) beta

theorem scaledGapAt_le (p j : ℕ) (hp : 0 < p) (beta : ℤ) :
    (scaledGapAt p j beta : ℝ) / maximumGapScale ≤
    ramseyMaxGap p 21 ((j : ℝ) / 10) := by
  have hpq : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hscale : 0 < maximumGapScale := by decide
  let u : ℚ := (j * (maximumGapScale / 10) : ℕ) / (maximumGapScale : ℚ)
  let b : ℚ := (beta : ℚ) / maximumGapScale
  have hsample : (u : ℝ) = (j : ℝ) / 10 := by
    have heq := congrArg (fun z : ℚ => (z : ℝ)) (sample_rescale j)
    simpa only [u, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using heq
  have hq : ratGap p 21 u b = (scaledGapAt p j beta : ℚ) / maximumGapScale := by
    unfold scaledGapAt u b
    exact intGap_scale p maximumGapScale 21 hscale
      (j * (maximumGapScale / 10) : ℕ) beta
  have hcast := congrArg (fun z : ℚ => (z : ℝ)) hq
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast] at hcast
  rw [← hcast, ratGap_cast p hpq 21 (by decide), hsample]
  have hbound : BddAbove (Set.range fun t : ℝ =>
      ramseyCircleGap p 21 ((j : ℝ) / 10) t) :=
    ⟨p, by
      rintro _ ⟨t, rfl⟩
      exact ramseyCircleGap_le_period hpR (by decide) _ t⟩
  exact le_csSup hbound (Set.mem_range_self (b : ℝ))

theorem screen_excluded_of_witness (p j : ℕ) (hp : 0 < p) (beta : ℤ)
    (witness : ((p-1)/4 * maximumGapScale : ℕ) < scaledGapAt p j beta) :
    ((p-1)/4 : ℕ) < ramseyMaxGap p 21 ((j : ℝ) / 10) := by
  have hscale : (0 : ℝ) < maximumGapScale := by
    exact_mod_cast (show 0 < maximumGapScale by decide)
  apply lt_of_lt_of_le _ (scaledGapAt_le p j hp beta)
  apply (lt_div_iff₀ hscale).2
  have h := (Int.cast_lt (R := ℝ)).mpr witness
  simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using h
