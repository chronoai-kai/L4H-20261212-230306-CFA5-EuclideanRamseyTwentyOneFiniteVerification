import SampleWitness

def scaledColumnCheck (p j r : ℕ) (bound : ℤ) : Bool :=
  (scaledCollisionColumn p j r).all fun beta => decide (scaledGapAt p j beta ≤ bound)

private theorem foldl_max_le (xs : List ℤ) (seed bound : ℤ)
    (seed_le : seed ≤ bound) (values_le : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max seed ≤ bound := by
  induction xs generalizing seed with
  | nil => exact seed_le
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih _ (max_le seed_le (values_le x (by simp)))
      (fun a ha => values_le a (List.mem_cons_of_mem _ ha))

theorem scaledMaximumGap_le_of_columns (p j : ℕ) (bound : ℤ) (hn : 0 ≤ bound)
    (checks : ∀ r : Fin 21, scaledColumnCheck p j r bound = true) :
    scaledMaximumGap p j ≤ bound := by
  unfold scaledMaximumGap
  apply foldl_max_le _ _ _ hn
  intro value hv
  obtain ⟨beta, hb, rfl⟩ := List.mem_map.mp hv
  obtain ⟨r, hr, hbeta⟩ := List.mem_flatMap.mp hb
  have checked := checks ⟨r, List.mem_range.mp hr⟩
  rw [scaledColumnCheck, List.all_eq_true] at checked
  exact of_decide_eq_true (checked beta hbeta)

theorem ramseySampleGap_eq_of_columns (p j : ℕ) (hp : 0 < p) (bound beta : ℤ)
    (hn : 0 ≤ bound) (checks : ∀ r : Fin 21, scaledColumnCheck p j r bound = true)
    (attains : scaledGapAt p j beta = bound) :
    ramseyMaxGap (p : ℝ) 21 ((j : ℝ)/10) = (bound : ℝ)/maximumGapScale := by
  have hscale : (0 : ℝ) < maximumGapScale := by
    exact_mod_cast (show 0 < maximumGapScale by decide)
  apply le_antisymm
  · have h := (Int.cast_le (R := ℝ)).mpr (scaledMaximumGap_le_of_columns p j bound hn checks)
    have hdiv := div_le_div_of_nonneg_right h hscale.le
    have hgap := congrArg (fun q : ℚ => (q : ℝ)) (scaledMaximumGap_eq p j)
    simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast,
      rationalMaximumGap_cast p 21 hp (by decide), Rat.cast_ofNat] at hgap
    rwa [← hgap]
  · rw [← attains]
    exact scaledGapAt_le p j hp beta
