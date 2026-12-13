import FullIntervalData

private def witnesses_0 : List CoverageWitness :=
  [⟨(32,1),9,(1,4655851200)⟩,
  ⟨(32,3),9,(1,4655851200)⟩,
  ⟨(32,5),9,(1,4655851200)⟩,
  ⟨(32,7),9,(1,4655851200)⟩,
  ⟨(32,9),9,(1,4655851200)⟩,
  ⟨(32,11),9,(1,4655851200)⟩,
  ⟨(32,13),9,(1,4655851200)⟩,
  ⟨(32,15),9,(1,4655851200)⟩]

private theorem checked_0 : coverageColumnCheck acceptedAt 32 witnesses_0 = true := by
  decide +kernel

private def column : List CoverageWitness := witnesses_0

private theorem checked_keys : (column.map (fun w => w.pair.2)).toFinset =
    columnCoveredKeys 32 := by
  decide +kernel

theorem certifiedCoverage32 (b : ℕ) (hb : b ∈ columnCoveredKeys 32) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 32 b z := by
  apply covered_of_column_checks acceptedAt _ column _ checked_keys b hb
  simp only [column, coverageColumnCheck_append, checked_0, Bool.and_true]
