import FullIntervalData
import coverage.Column1
import coverage.Column2
import coverage.Column3
import coverage.Column4
import coverage.Column5
import coverage.Column6
import coverage.Column7
import coverage.Column8
import coverage.Column9
import coverage.Column10
import coverage.Column11
import coverage.Column12
import coverage.Column13
import coverage.Column14
import coverage.Column15
import coverage.Column16
import coverage.Column17
import coverage.Column18
import coverage.Column19
import coverage.Column20
import coverage.Column21
import coverage.Column22
import coverage.Column23
import coverage.Column24
import coverage.Column25
import coverage.Column26
import coverage.Column27
import coverage.Column28
import coverage.Column29
import coverage.Column30
import coverage.Column31
import coverage.Column32

private theorem remaining_have_coverage (q : ℕ × ℕ) (member : q ∈ ramseyTwentyOneRemainingPairs)
    (hn : q ∉ excludedRatios) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers q.1 q.2 z := by
  obtain ⟨a,b⟩ := q
  obtain ⟨hlo,hhi,hcol⟩ := candidate_column (a,b) member hn
  change 1 ≤ a at hlo
  change a ≤ 32 at hhi
  interval_cases a
  · exact certifiedCoverage1 b hcol
  · exact certifiedCoverage2 b hcol
  · exact certifiedCoverage3 b hcol
  · exact certifiedCoverage4 b hcol
  · exact certifiedCoverage5 b hcol
  · exact certifiedCoverage6 b hcol
  · exact certifiedCoverage7 b hcol
  · exact certifiedCoverage8 b hcol
  · exact certifiedCoverage9 b hcol
  · exact certifiedCoverage10 b hcol
  · exact certifiedCoverage11 b hcol
  · exact certifiedCoverage12 b hcol
  · exact certifiedCoverage13 b hcol
  · exact certifiedCoverage14 b hcol
  · exact certifiedCoverage15 b hcol
  · exact certifiedCoverage16 b hcol
  · exact certifiedCoverage17 b hcol
  · exact certifiedCoverage18 b hcol
  · exact certifiedCoverage19 b hcol
  · exact certifiedCoverage20 b hcol
  · exact certifiedCoverage21 b hcol
  · exact certifiedCoverage22 b hcol
  · exact certifiedCoverage23 b hcol
  · exact certifiedCoverage24 b hcol
  · exact certifiedCoverage25 b hcol
  · exact certifiedCoverage26 b hcol
  · exact certifiedCoverage27 b hcol
  · exact certifiedCoverage28 b hcol
  · exact certifiedCoverage29 b hcol
  · exact certifiedCoverage30 b hcol
  · exact certifiedCoverage31 b hcol
  · exact certifiedCoverage32 b hcol

private theorem excluded_subset (q : ℕ × ℕ) (member : q ∈ excludedRatios) :
    q ∈ ramseyTwentyOneRemainingPairs := by
  simp only [excludedRatios, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem missed_1_4 :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 1 4 z := by
  apply no_coverage_of_checks acceptedAt (1,4)
  intro p hlo hhi
  interval_cases p <;> decide +kernel

private theorem missed_1_8 :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 1 8 z := by
  apply no_coverage_of_checks acceptedAt (1,8)
  intro p hlo hhi
  interval_cases p <;> decide +kernel

private theorem missed_1_9 :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 1 9 z := by
  apply no_coverage_of_checks acceptedAt (1,9)
  intro p hlo hhi
  interval_cases p <;> decide +kernel

private theorem missed_1_10 :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 1 10 z := by
  apply no_coverage_of_checks acceptedAt (1,10)
  intro p hlo hhi
  interval_cases p <;> decide +kernel

private theorem missed_2_11 :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 2 11 z := by
  apply no_coverage_of_checks acceptedAt (2,11)
  intro p hlo hhi
  interval_cases p <;> decide +kernel

private theorem missed_2_15 :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 2 15 z := by
  apply no_coverage_of_checks acceptedAt (2,15)
  intro p hlo hhi
  interval_cases p <;> decide +kernel

private theorem missed_2_23 :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 2 23 z := by
  apply no_coverage_of_checks acceptedAt (2,23)
  intro p hlo hhi
  interval_cases p <;> decide +kernel

private theorem missed_3_4 :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 3 4 z := by
  apply no_coverage_of_checks acceptedAt (3,4)
  intro p hlo hhi
  interval_cases p <;> decide +kernel

private theorem excluded_have_no_coverage (q : ℕ × ℕ) (member : q ∈ excludedRatios) :
    ¬ ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers q.1 q.2 z := by
  simp only [excludedRatios, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact missed_1_4
    | exact missed_1_8
    | exact missed_1_9
    | exact missed_1_10
    | exact missed_2_11
    | exact missed_2_15
    | exact missed_2_23
    | exact missed_3_4

theorem certified_uncovered : rationalUncoveredPairs (tableAllIntervals acceptedAt) = excludedRatios :=
  rationalUncovered_eq_of_certificates _ _ excluded_subset remaining_have_coverage excluded_have_no_coverage
