import FullIntervalData

private def witnesses_0 : List CoverageWitness :=
  [⟨(31,1),9,(1,4655851200)⟩,
  ⟨(31,2),9,(1,4655851200)⟩,
  ⟨(31,3),9,(1,4655851200)⟩,
  ⟨(31,4),9,(1,4655851200)⟩,
  ⟨(31,5),9,(1,4655851200)⟩,
  ⟨(31,6),9,(1,4655851200)⟩,
  ⟨(31,7),9,(1,4655851200)⟩,
  ⟨(31,8),9,(1,4655851200)⟩,
  ⟨(31,9),9,(1,4655851200)⟩,
  ⟨(31,10),9,(1,4655851200)⟩,
  ⟨(31,11),9,(1,4655851200)⟩,
  ⟨(31,12),9,(1,4655851200)⟩,
  ⟨(31,13),9,(1,4655851200)⟩,
  ⟨(31,14),9,(1,4655851200)⟩,
  ⟨(31,15),9,(1,4655851200)⟩,
  ⟨(31,16),9,(1,4655851200)⟩,
  ⟨(31,17),9,(1,4655851200)⟩,
  ⟨(31,18),9,(1,4655851200)⟩,
  ⟨(31,19),9,(1,4655851200)⟩,
  ⟨(31,20),9,(1,4655851200)⟩]

private theorem checked_0 : coverageColumnCheck acceptedAt 31 witnesses_0 = true := by
  decide +kernel

private def witnesses_1 : List CoverageWitness :=
  [⟨(31,21),9,(1,4655851200)⟩,
  ⟨(31,22),9,(1,4655851200)⟩,
  ⟨(31,23),9,(1,4655851200)⟩,
  ⟨(31,24),9,(1,4655851200)⟩,
  ⟨(31,25),9,(1,4655851200)⟩,
  ⟨(31,26),9,(1,4655851200)⟩,
  ⟨(31,27),9,(1,4655851200)⟩,
  ⟨(31,28),9,(1,4655851200)⟩,
  ⟨(31,29),9,(1,4655851200)⟩,
  ⟨(31,30),9,(1,4655851200)⟩]

private theorem checked_1 : coverageColumnCheck acceptedAt 31 witnesses_1 = true := by
  decide +kernel

private def column : List CoverageWitness := witnesses_0 ++ witnesses_1

private theorem checked_keys : (column.map (fun w => w.pair.2)).toFinset =
    columnCoveredKeys 31 := by
  decide +kernel

theorem certifiedCoverage31 (b : ℕ) (hb : b ∈ columnCoveredKeys 31) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 31 b z := by
  apply covered_of_column_checks acceptedAt _ column _ checked_keys b hb
  simp only [column, coverageColumnCheck_append, checked_0, checked_1, Bool.and_true]
