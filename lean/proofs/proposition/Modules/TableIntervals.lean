import RationalCoverage
import CertificateBounds
import SampleNormalization

def tableInterval (p : ℕ) (entry : ℕ × ℤ) : ℕ × ℕ × ℚ × ℚ :=
  let s := (p-1)/4
  let u := (entry.1 : ℚ)/10
  let δ := ((s : ℚ) - (entry.2 : ℚ)/maximumGapScale)/100
  (p,s,u-δ,u+δ)

def tablePeriodIntervals (p : ℕ) (entries : List (ℕ × ℤ)) : Finset (ℕ × ℕ × ℚ × ℚ) :=
  entries.toFinset.image (tableInterval p)

def tableEntryExact (p : ℕ) (entry : ℕ × ℤ) : Prop :=
  ramseyMaxGap (p : ℝ) 21 ((entry.1 : ℝ)/10) = (entry.2 : ℝ)/maximumGapScale

def tableEntryAdmissible (p : ℕ) (entry : ℕ × ℤ) : Prop :=
  (entry.2 : ℚ)/maximumGapScale ≤ (((p-1)/4 : ℕ) : ℚ)

def rejectionChecks (p : ℕ) (entries : List (ℕ × ℤ)) : Bool :=
  entries.all fun entry =>
    decide (((p-1)/4 * maximumGapScale : ℕ) < scaledGapAt p entry.1 entry.2)

theorem rejectionChecks_append (p : ℕ) (left right : List (ℕ × ℤ)) :
    rejectionChecks p (left ++ right) = (rejectionChecks p left && rejectionChecks p right) := by
  simp only [rejectionChecks, List.all_append]

theorem rejected_of_checks (p : ℕ) (hp : 0 < p) (entries : List (ℕ × ℤ))
    (checks : rejectionChecks p entries = true) :
    ∀ entry ∈ entries, ((p-1)/4 : ℕ) < ramseyMaxGap p 21 ((entry.1 : ℝ)/10) := by
  rw [rejectionChecks, List.all_eq_true] at checks
  intro entry he
  exact screen_excluded_of_witness p entry.1 hp entry.2 (of_decide_eq_true (checks entry he))

theorem exact_period_intervals (p : ℕ) (hp : 0 < p)
    (accepted rejected : List (ℕ × ℤ))
    (acceptExact : ∀ e ∈ accepted, tableEntryExact p e)
    (admissible : ∀ e ∈ accepted, tableEntryAdmissible p e)
    (rejectProof : ∀ e ∈ rejected,
      ((p-1)/4 : ℕ) < ramseyMaxGap p 21 ((e.1 : ℝ)/10))
    (keys : (accepted.map Prod.fst).toFinset ∪ (rejected.map Prod.fst).toFinset =
      Finset.range (5*p)) :
    tablePeriodIntervals p accepted =
      ((Finset.range (5*p)).filter (fun j =>
        rationalScreenGap ⟨p, j⟩ ≤ ((p-1)/4 : ℕ))).image
        (fun j => rationalScreenInterval ⟨p, j⟩) := by
  have gap_eq (e : ℕ × ℤ) (he : e ∈ accepted) :
      rationalScreenGap ⟨p, e.1⟩ = (e.2 : ℚ)/maximumGapScale := by
    apply (Rat.cast_inj (α := ℝ)).mp
    rw [rationalScreenGap_cast _ hp, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact acceptExact e he
  have interval_eq (e : ℕ × ℤ) (he : e ∈ accepted) :
      rationalScreenInterval ⟨p, e.1⟩ = tableInterval p e := by
    simp only [rationalScreenInterval, tableInterval, gap_eq e he]
  ext x
  unfold tablePeriodIntervals
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Finset.mem_range]
  constructor
  · rintro ⟨e, he, rfl⟩
    use e.1
    have hm : e.1 ∈ (accepted.map Prod.fst).toFinset := List.mem_toFinset.mpr
      (List.mem_map_of_mem he)
    have hrange := Finset.mem_union_left (rejected.map Prod.fst).toFinset hm
    rw [keys, Finset.mem_range] at hrange
    exact ⟨⟨hrange, gap_eq e he ▸ admissible e he⟩, interval_eq e he⟩
  · rintro ⟨j, ⟨hj, hgap⟩, rfl⟩
    have hkeys : j ∈ (accepted.map Prod.fst).toFinset ∪ (rejected.map Prod.fst).toFinset := by
      rw [keys, Finset.mem_range]
      exact hj
    rcases Finset.mem_union.mp hkeys with h | h
    · obtain ⟨e, he, hej⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ⟨e, he, by rw [← hej, interval_eq e he]⟩
    · obtain ⟨e, he, hej⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have hgapR : (rationalScreenGap ⟨p, j⟩ : ℝ) ≤ (((p-1)/4 : ℕ) : ℝ) := by exact_mod_cast hgap
      rw [rationalScreenGap_cast _ hp, ← hej] at hgapR
      exact (lt_irrefl _ ((rejectProof e he).trans_le hgapR)).elim

def rationalPeriodIntervals (p : ℕ) : Finset (ℕ × ℕ × ℚ × ℚ) :=
  ((Finset.range (5*p)).filter (fun j =>
    rationalScreenGap ⟨p, j⟩ ≤ ((p-1)/4 : ℕ))).image
    (fun j => rationalScreenInterval ⟨p, j⟩)

private theorem split_intervals (periods : Finset ℕ) :
    (((periods.sigma (fun p => Finset.range (5*p))).filter (fun x =>
      rationalScreenGap x ≤ ((x.1-1)/4 : ℕ))).image rationalScreenInterval) =
      periods.biUnion rationalPeriodIntervals := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sigma, Finset.mem_biUnion,
    rationalPeriodIntervals]
  constructor
  · rintro ⟨⟨p,j⟩, ⟨⟨hp, hj⟩, hgap⟩, rfl⟩
    exact ⟨p, hp, j, ⟨hj,hgap⟩, rfl⟩
  · rintro ⟨p, hp, j, ⟨hj,hgap⟩, rfl⟩
    exact ⟨⟨p,j⟩, ⟨⟨hp,hj⟩, hgap⟩, rfl⟩

def tableAllIntervals (accepted : ℕ → List (ℕ × ℤ)) : Finset (ℕ × ℕ × ℚ × ℚ) :=
  (Finset.Icc 9 65).biUnion (fun p => tablePeriodIntervals p (accepted p))

theorem tableAllIntervals_eq (accepted : ℕ → List (ℕ × ℤ))
    (correct : ∀ p ∈ Finset.Icc 9 65,
      tablePeriodIntervals p (accepted p) = rationalPeriodIntervals p) :
    tableAllIntervals accepted = rationalScreenIntervals := by
  have same (periods : Finset ℕ) (h : ∀ p ∈ periods,
      tablePeriodIntervals p (accepted p) = rationalPeriodIntervals p) :
      periods.biUnion (fun p => tablePeriodIntervals p (accepted p)) =
      periods.biUnion rationalPeriodIntervals := by
    exact Finset.biUnion_congr rfl h
  change (Finset.Icc 9 65).biUnion (fun p => tablePeriodIntervals p (accepted p)) = _
  rw [same _ correct, ← split_intervals]
  rfl

theorem tablePeriodIntervals_mem (p : ℕ) (entries : List (ℕ × ℤ))
    (entry : ℕ × ℤ) (membership : entry ∈ entries) :
    tableInterval p entry ∈ tablePeriodIntervals p entries :=
  Finset.mem_image_of_mem _ (List.mem_toFinset.mpr membership)

theorem mem_tableAllIntervals (accepted : ℕ → List (ℕ × ℤ)) {p : ℕ}
    (hp : 9 ≤ p ∧ p ≤ 65) {e : ℕ × ℤ} (he : e ∈ accepted p) :
    tableInterval p e ∈ tableAllIntervals accepted := by
  rw [tableAllIntervals, Finset.mem_biUnion]
  refine ⟨p, ?_, tablePeriodIntervals_mem p _ e he⟩
  rw [Finset.mem_Icc]
  exact hp

theorem tableAllIntervals_card (accepted : ℕ → List (ℕ × ℤ)) :
    (tableAllIntervals accepted).card =
      ∑ p ∈ Finset.Icc 9 65, (tablePeriodIntervals p (accepted p)).card := by
  have disjoint (p q : ℕ) (hn : p ≠ q) :
      Disjoint (tablePeriodIntervals p (accepted p)) (tablePeriodIntervals q (accepted q)) := by
    unfold tablePeriodIntervals
    apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    exact hn (congrArg Prod.fst hb.symm)
  unfold tableAllIntervals
  exact Finset.card_biUnion (fun p _ q _ hn => disjoint p q hn)
