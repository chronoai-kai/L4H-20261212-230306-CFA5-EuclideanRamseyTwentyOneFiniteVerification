import GapSymmetry

theorem ramseySampleGap_scale (p j a b : ℕ) (hp : 0 < p) (ha : 0 < a)
    (ratio : a*j = p*b) :
    ramseyMaxGap (p : ℝ) 21 ((j : ℝ)/10) =
      ((p : ℝ)/a) * ramseyMaxGap (a : ℝ) 21 ((b : ℝ)/10) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hscale : (0 : ℝ) < (p : ℝ)/a := div_pos hpR haR
  have hrep := ramseyMaxGap_scale haR hscale (by decide : 0 < 21) ((b : ℝ)/10)
  have hr : (a : ℝ)*j = (p : ℝ)*b := by exact_mod_cast ratio
  have hsamp : (p : ℝ)/a * ((b : ℝ)/10) = (j : ℝ)/10 := by
    field_simp [haR.ne']
    linear_combination -hr
  rw [div_mul_cancel₀ _ haR.ne', hsamp] at hrep
  exact hrep

theorem ramseySampleGap_reflect (p j : ℕ) (hp : 0 < p) (hj : j ≤ 5*p) :
    ramseyMaxGap (p : ℝ) 21 (((5*p-j : ℕ) : ℝ)/10) =
      ramseyMaxGap (p : ℝ) 21 ((j : ℝ)/10) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcoef : (((5*p-j : ℕ) : ℝ)/10) = (p : ℝ)/2-(j : ℝ)/10 := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [hcoef]
  exact ramseyMaxGap_reflect hpR (by decide) ((j : ℝ)/10)
