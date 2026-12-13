import RationalMaximum
import PairCount

def rationalScreenSamples : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 9 65).sigma (fun p => Finset.range (5*p))

def rationalScreenGap (x : Σ _ : ℕ, ℕ) : ℚ :=
  rationalMaximumGap x.1 21 ((x.2 : ℚ)/10)

def rationalScreenAccepted : Finset (Σ _ : ℕ, ℕ) :=
  rationalScreenSamples.filter (fun x => rationalScreenGap x ≤ ((x.1-1)/4 : ℕ))

def rationalScreenInterval (x : Σ _ : ℕ, ℕ) : ℕ × ℕ × ℚ × ℚ :=
  let s : ℕ := (x.1-1)/4
  let u := (x.2 : ℚ)/10
  let δ := ((s : ℚ)-rationalScreenGap x)/100
  (x.1,s,u-δ,u+δ)

def rationalScreenIntervals : Finset (ℕ × ℕ × ℚ × ℚ) :=
  rationalScreenAccepted.image rationalScreenInterval

def castScreenInterval (z : ℕ × ℕ × ℚ × ℚ) : ℕ × ℕ × ℝ × ℝ :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2)

theorem castScreenInterval_injective : Function.Injective castScreenInterval := by
  rintro ⟨p, s, lo, hi⟩ ⟨p', s', lo', hi'⟩ h
  simpa [castScreenInterval] using h

theorem rationalScreenGap_cast (x : Σ _ : ℕ, ℕ) (hp : 0 < x.1) :
    (rationalScreenGap x : ℝ) = ramseyMaxGap x.1 21 ((x.2 : ℝ)/10) := by
  unfold rationalScreenGap
  rw [rationalMaximumGap_cast x.1 21 (by exact hp) (by decide), Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat]

private theorem screenSample_pos (lower upper : ℕ) (hlo : 0 < lower)
    (x : Σ _ : ℕ, ℕ) (hx : x ∈ (Finset.Icc lower upper).sigma (fun p => Finset.range (5*p))) :
    0 < x.1 := by
  rw [Finset.mem_sigma, Finset.mem_Icc] at hx
  omega

private theorem rationalScreenMap_cast (samples : Finset (Σ _ : ℕ, ℕ))
    (pos : ∀ x ∈ samples, 0 < x.1) :
    ((samples.filter (fun x => rationalScreenGap x ≤ ((x.1-1)/4 : ℕ))).image
      rationalScreenInterval).image castScreenInterval =
    (samples.filter (fun x => ramseyMaxGap x.1 21 ((x.2 : ℝ)/10) ≤
        (((x.1-1)/4 : ℕ) : ℝ))).image
      (fun x =>
        let s : ℕ := (x.1-1)/4
        let u := (x.2 : ℝ)/10
        let δ := ((s : ℝ)-ramseyMaxGap x.1 21 u)/100
        (x.1,s,u-δ,u+δ)) := by
  classical
  have accepted_eq : samples.filter (fun x => rationalScreenGap x ≤ ((x.1-1)/4 : ℕ)) =
      samples.filter (fun x =>
        ramseyMaxGap x.1 21 ((x.2 : ℝ)/10) ≤ (((x.1-1)/4 : ℕ) : ℝ)) := by
    apply Finset.filter_congr
    intro x hx
    rw [← rationalScreenGap_cast x (pos x hx), ← Rat.cast_natCast (α := ℝ)]
    exact (Rat.cast_le (K := ℝ)).symm
  rw [Finset.image_image, accepted_eq]
  apply Finset.image_congr
  intro x hx
  have hs : x ∈ samples := Finset.mem_of_mem_filter x hx
  simp only [Function.comp_apply, rationalScreenInterval, castScreenInterval,
    Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
    rationalScreenGap_cast x (pos x hs)]

theorem rationalScreenIntervals_cast :
    rationalScreenIntervals.image castScreenInterval = ramseyTwentyOneScreenIntervals :=
  rationalScreenMap_cast rationalScreenSamples (screenSample_pos 9 65 (by decide))
