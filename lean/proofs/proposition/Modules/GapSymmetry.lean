import Attainment

private theorem circleGap_affine_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {m : ℕ} (hm : 0 < m) (u b v d : ℝ) {c : ℝ} (hc : 0 < c)
    (transport : ∀ x, periodicMem q (ramseyPoints q m v d) (c * x) →
      periodicMem p (ramseyPoints p m u b) x) :
    c * ramseyCircleGap p m u b ≤ ramseyCircleGap q m v d := by
  rw [ramseyCircleGap_eq_circularGap, ramseyCircleGap_eq_circularGap]
  obtain ⟨a, z, hlen, hgap⟩ := circularGap_realized p hp (ramseyPoints p m u b)
    (ramseyPoints_length_pos p hm u b) (ramseyPoints_ordered p m u b)
    (ramseyPoints_in_range hp m u b)
  have hscaled := emptyArc_length_le q hq (ramseyPoints q m v d)
    (ramseyPoints_length_pos q hm v d) (ramseyPoints_in_range hq m v d) (c*a) (c*z)
    (by
      intro x hx hr
      have hmul : c * (x / c) = x := by field_simp
      have hmapped := transport (x / c) (by rwa [hmul])
      exact hgap _ hmapped ⟨(lt_div_iff₀ hc).mpr (by linarith [hr.1]),
        (div_lt_iff₀ hc).mpr (by linarith [hr.2])⟩)
  rw [← hlen, mul_sub]
  exact hscaled

private theorem scale_periodic_mem (p : ℝ) (m : ℕ) (u b x : ℝ) {c : ℝ} (hc : 0 < c) :
    periodicMem (c*p) (ramseyPoints (c*p) m (c*u) (c*b)) (c*x) ↔
    periodicMem p (ramseyPoints p m u b) x := by
  rw [ramseyPoints_periodic_mem, ramseyPoints_periodic_mem]
  simp only [neg_mul]
  constructor
  · rintro ⟨k, hk, z, hz⟩
    refine ⟨k, hk, z, (mul_left_cancel₀ hc.ne' ?_)⟩
    linear_combination hz
  · rintro ⟨k, hk, z, hz⟩
    exact ⟨k, hk, z, by linear_combination c * hz⟩

theorem ramseyCircleGap_scale {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) (u b : ℝ) :
    ramseyCircleGap (c*p) m (c*u) (c*b) = c * ramseyCircleGap p m u b := by
  apply le_antisymm
  · have h := circleGap_affine_le (mul_pos hc hp) hp hm (c*u) (c*b) u b
      (inv_pos.mpr hc) (by
        intro x hx
        have heq : c * (c⁻¹*x) = x := by field_simp
        rw [← heq]
        exact (scale_periodic_mem p m u b _ hc).mpr hx)
    rwa [inv_mul_le_iff₀ hc] at h
  · exact circleGap_affine_le hp (mul_pos hc hp) hm u b (c*u) (c*b) hc
      (fun x => (scale_periodic_mem p m u b x hc).mp)

theorem ramseyMaxGap_scale {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ramseyMaxGap (c*p) m (c*u) = c * ramseyMaxGap p m u := by
  have period_bound {a : ℝ} (ha : 0 < a) (v : ℝ) :
      BddAbove (Set.range fun β : ℝ => ramseyCircleGap a m v β) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨β, rfl⟩
    exact ramseyCircleGap_le_period ha hm v β
  apply le_antisymm
  · obtain ⟨b, hb⟩ := ramseyCircleGap_attained (mul_pos hc hp) hm (c*u)
    have hx : c * (b / c) = b := by field_simp
    rw [hb, ← hx, ramseyCircleGap_scale hp hc hm]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact le_csSup (period_bound hp u) (Set.mem_range_self _)
  · obtain ⟨b, hb⟩ := ramseyCircleGap_attained hp hm u
    rw [hb, ← ramseyCircleGap_scale hp hc hm]
    exact le_csSup (period_bound (mul_pos hc hp) (c*u)) (Set.mem_range_self _)

private theorem circleGap_neg_le {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (u b : ℝ) :
    ramseyCircleGap p m u b ≤ ramseyCircleGap p m (-u) (-b) := by
  rw [ramseyCircleGap_eq_circularGap, ramseyCircleGap_eq_circularGap]
  obtain ⟨a, z, hlen, hgap⟩ := circularGap_realized p hp (ramseyPoints p m u b)
    (ramseyPoints_length_pos p hm u b) (ramseyPoints_ordered p m u b)
    (ramseyPoints_in_range hp m u b)
  have hreflect := emptyArc_length_le p hp (ramseyPoints p m (-u) (-b))
    (ramseyPoints_length_pos p hm (-u) (-b)) (ramseyPoints_in_range hp m (-u) (-b))
    (-z) (-a) (by
      intro x hx hrange
      obtain ⟨k, hk, w, h⟩ := (ramseyPoints_periodic_mem p m (-u) (-b) x).mp hx
      have hmem : periodicMem p (ramseyPoints p m u b) (-x) :=
        (ramseyPoints_periodic_mem p m u b (-x)).mpr
          ⟨k, hk, -w, by push_cast; linear_combination -h⟩
      exact hgap (-x) hmem ⟨by linarith [hrange.2], by linarith [hrange.1]⟩)
  rw [← hlen]
  linarith

theorem ramseyCircleGap_neg {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u b : ℝ) :
    ramseyCircleGap p m (-u) (-b) = ramseyCircleGap p m u b :=
  le_antisymm (by simpa using circleGap_neg_le hp hm (-u) (-b))
    (circleGap_neg_le hp hm u b)

theorem ramseyMaxGap_neg {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ramseyMaxGap p m (-u) = ramseyMaxGap p m u := by
  unfold ramseyMaxGap
  congr 1
  ext t
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨-b, ?_⟩
    simpa using (ramseyCircleGap_neg hp hm u (-b)).symm
  · rintro ⟨b, rfl⟩
    exact ⟨-b, ramseyCircleGap_neg hp hm u b⟩

private theorem halfPeriod_mem (p : ℝ) (m : ℕ) (u b x : ℝ) :
    periodicMem p (ramseyPoints p m (u + p/2) (b - p/2)) x ↔
    periodicMem p (ramseyPoints p m u b) x := by
  rw [ramseyPoints_periodic_mem, ramseyPoints_periodic_mem]
  have parity (k : ℕ) : ∃ w : ℤ, (k : ℝ) * ((k : ℝ)-1) = 2 * (w : ℝ) := by
    obtain ⟨w, hw⟩ := Int.even_mul_pred_self (k : ℤ)
    refine ⟨w, ?_⟩
    have h := congrArg (fun t : ℤ => (t : ℝ)) hw
    push_cast at h
    linarith
  constructor
  · rintro ⟨k, hk, z, hz⟩
    obtain ⟨w, hw⟩ := parity k
    refine ⟨k, hk, z-w, ?_⟩
    push_cast
    linear_combination hz - p/2 * hw
  · rintro ⟨k, hk, z, hz⟩
    obtain ⟨w, hw⟩ := parity k
    refine ⟨k, hk, z+w, ?_⟩
    push_cast
    linear_combination hz + p/2 * hw

private theorem halfPeriod_phase {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u b : ℝ) :
    ramseyCircleGap p m (u + p/2) (b - p/2) = ramseyCircleGap p m u b := by
  apply le_antisymm
  · simpa using circleGap_affine_le hp hp hm (u+p/2) (b-p/2) u b zero_lt_one
      (fun x hx => (halfPeriod_mem p m u b x).mpr (by simpa using hx))
  · simpa using circleGap_affine_le hp hp hm u b (u+p/2) (b-p/2) zero_lt_one
      (fun x hx => (halfPeriod_mem p m u b x).mp (by simpa using hx))

theorem ramseyMaxGap_halfPeriod {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ramseyMaxGap p m (u + p / 2) = ramseyMaxGap p m u := by
  unfold ramseyMaxGap
  congr 1
  ext t
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨b + p/2, ?_⟩
    simpa only [add_sub_cancel_right] using (halfPeriod_phase hp hm u (b+p/2)).symm
  · rintro ⟨b, rfl⟩
    exact ⟨b-p/2, halfPeriod_phase hp hm u b⟩

theorem ramseyMaxGap_reflect {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ramseyMaxGap p m (p/2-u) = ramseyMaxGap p m u := by
  rw [sub_eq_neg_add, ramseyMaxGap_halfPeriod hp hm, ramseyMaxGap_neg hp hm]
