import TableIntervals

structure CoverageWitness where
  pair : ℕ × ℕ
  period : ℕ
  interval : ℕ × ℤ

def coverageWitnessCheck (accepted : ℕ → List (ℕ × ℤ)) (w : CoverageWitness) : Bool :=
  decide (9 ≤ w.period ∧ w.period ≤ 65 ∧ w.interval ∈ accepted w.period ∧
    rationalIntervalCovers w.pair.1 w.pair.2 (tableInterval w.period w.interval))

private theorem coverage_for_periods (periods : Finset ℕ)
    (includes : ∀ p, 9 ≤ p → p ≤ 65 → p ∈ periods)
    (accepted : ℕ → List (ℕ × ℤ)) (w : CoverageWitness)
    (checked : coverageWitnessCheck accepted w = true) :
    ∃ z ∈ periods.biUnion (fun p => tablePeriodIntervals p (accepted p)),
      rationalIntervalCovers w.pair.1 w.pair.2 z := by
  unfold coverageWitnessCheck at checked
  obtain ⟨hlo,hhi,hentry,hcov⟩ := of_decide_eq_true checked
  refine ⟨tableInterval w.period w.interval, ?_, hcov⟩
  rw [Finset.mem_biUnion]
  exact ⟨w.period, includes w.period hlo hhi, tablePeriodIntervals_mem _ _ _ hentry⟩

theorem coverage_of_witness_check (accepted : ℕ → List (ℕ × ℤ)) (w : CoverageWitness)
    (checked : coverageWitnessCheck accepted w = true) :
    ∃ z ∈ tableAllIntervals accepted, rationalIntervalCovers w.pair.1 w.pair.2 z :=
  coverage_for_periods (Finset.Icc 9 65) (fun _ hlo hhi => Finset.mem_Icc.mpr ⟨hlo,hhi⟩)
    accepted w checked

theorem coverage_of_witness_checks (accepted : ℕ → List (ℕ × ℤ)) (witnesses : List CoverageWitness)
    (checked : witnesses.all (coverageWitnessCheck accepted) = true)
    (q : ℕ × ℕ) (membership : q ∈ witnesses.map CoverageWitness.pair) :
    ∃ z ∈ tableAllIntervals accepted, rationalIntervalCovers q.1 q.2 z := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp membership
  exact coverage_of_witness_check accepted w (List.all_eq_true.mp checked w hw)

def intervalMissesCheck (accepted : ℕ → List (ℕ × ℤ)) (q : ℕ × ℕ) (p : ℕ) : Bool :=
  (accepted p).all (fun entry => decide (¬ rationalIntervalCovers q.1 q.2 (tableInterval p entry)))

private theorem no_coverage_for_periods (periods : Finset ℕ)
    (accepted : ℕ → List (ℕ × ℤ)) (q : ℕ × ℕ)
    (checked : ∀ p ∈ periods, intervalMissesCheck accepted q p = true) :
    ¬ ∃ z ∈ periods.biUnion (fun p => tablePeriodIntervals p (accepted p)),
      rationalIntervalCovers q.1 q.2 z := by
  intro ⟨z, hz, hc⟩
  rw [Finset.mem_biUnion] at hz
  obtain ⟨p,hp,hz⟩ := hz
  rw [tablePeriodIntervals, Finset.mem_image] at hz
  simp only [List.mem_toFinset] at hz
  obtain ⟨entry, hentry, rfl⟩ := hz
  have hmiss := checked p hp
  rw [intervalMissesCheck, List.all_eq_true] at hmiss
  exact (of_decide_eq_true (hmiss entry hentry)) hc

theorem no_coverage_of_checks (accepted : ℕ → List (ℕ × ℤ)) (q : ℕ × ℕ)
    (checked : ∀ p, 9 ≤ p → p ≤ 65 → intervalMissesCheck accepted q p = true) :
    ¬ ∃ z ∈ tableAllIntervals accepted, rationalIntervalCovers q.1 q.2 z :=
  no_coverage_for_periods (Finset.Icc 9 65) accepted q
    (fun p hp => checked p (Finset.mem_Icc.mp hp).1 (Finset.mem_Icc.mp hp).2)

theorem rationalUncovered_eq_of_certificates
    (intervals : Finset (ℕ × ℕ × ℚ × ℚ)) (excluded : Finset (ℕ × ℕ))
    (subset : ∀ q ∈ excluded, q ∈ ramseyTwentyOneRemainingPairs)
    (covered : ∀ q ∈ ramseyTwentyOneRemainingPairs, q ∉ excluded →
      ∃ z ∈ intervals, rationalIntervalCovers q.1 q.2 z)
    (uncovered : ∀ q ∈ excluded, ¬ ∃ z ∈ intervals, rationalIntervalCovers q.1 q.2 z) :
    rationalUncoveredPairs intervals = excluded := by
  ext q
  rw [rationalUncoveredPairs, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hno⟩
    by_contra hn
    exact hno (covered q hq hn)
  · intro hq
    exact ⟨subset q hq, uncovered q hq⟩

def excludedRatios : Finset (ℕ × ℕ) :=
  {(1,4),(1,8),(1,9),(1,10),(2,11),(2,15),(2,23),(3,4)}

def columnCoveredKeys (a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 524).filter (fun b =>
    a.Coprime b ∧ 175*a+11*b < 5775 ∧ (a,b) ∉ excludedRatios)

theorem candidate_column (q : ℕ × ℕ) (hq : q ∈ ramseyTwentyOneRemainingPairs)
    (hn : q ∉ excludedRatios) : 1 ≤ q.1 ∧ q.1 ≤ 32 ∧ q.2 ∈ columnCoveredKeys q.1 := by
  simp only [ramseyTwentyOneRemainingPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hq
  exact ⟨hq.1.1.1, hq.1.1.2,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hq.1.2, hq.2.1, hq.2.2, hn⟩⟩

def coverageColumnCheck (accepted : ℕ → List (ℕ × ℤ)) (a : ℕ)
    (witnesses : List CoverageWitness) : Bool :=
  witnesses.all (fun w => decide (w.pair.1 = a) && coverageWitnessCheck accepted w)

theorem coverageColumnCheck_append (accepted : ℕ → List (ℕ × ℤ)) (a : ℕ)
    (left right : List CoverageWitness) :
    coverageColumnCheck accepted a (left ++ right) =
      (coverageColumnCheck accepted a left && coverageColumnCheck accepted a right) := by
  simp only [coverageColumnCheck,List.all_append]

theorem covered_of_column_checks (accepted : ℕ → List (ℕ × ℤ)) (a : ℕ)
    (witnesses : List CoverageWitness)
    (checked : coverageColumnCheck accepted a witnesses = true)
    (keys : (witnesses.map (fun w => w.pair.2)).toFinset = columnCoveredKeys a)
    (b : ℕ) (hb : b ∈ columnCoveredKeys a) :
    ∃ z ∈ tableAllIntervals accepted, rationalIntervalCovers a b z := by
  rw [← keys, List.mem_toFinset] at hb
  obtain ⟨w, hw, hwright⟩ := List.mem_map.mp hb
  rw [coverageColumnCheck, List.all_eq_true] at checked
  have h := Bool.and_eq_true_iff.mp (checked w hw)
  have hwleft : w.pair.1 = a := of_decide_eq_true h.1
  simpa only [hwleft, hwright] using coverage_of_witness_check accepted w h.2
