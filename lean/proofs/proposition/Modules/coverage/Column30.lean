import FullIntervalData

private def witnesses_0 : List CoverageWitness :=
  [⟨(30,1),9,(1,4655851200)⟩,
  ⟨(30,7),9,(1,4655851200)⟩,
  ⟨(30,11),9,(1,4655851200)⟩,
  ⟨(30,13),9,(1,4655851200)⟩,
  ⟨(30,17),9,(1,4655851200)⟩,
  ⟨(30,19),9,(1,4655851200)⟩,
  ⟨(30,23),9,(1,4655851200)⟩,
  ⟨(30,29),9,(1,4655851200)⟩,
  ⟨(30,31),9,(1,4655851200)⟩,
  ⟨(30,37),9,(1,4655851200)⟩,
  ⟨(30,41),9,(1,4655851200)⟩,
  ⟨(30,43),9,(1,4655851200)⟩,
  ⟨(30,47),9,(1,4655851200)⟩]

private theorem checked_0 : coverageColumnCheck acceptedAt 30 witnesses_0 = true := by
  decide +kernel

private def column : List CoverageWitness := witnesses_0

private theorem checked_keys : (column.map (fun w => w.pair.2)).toFinset =
    columnCoveredKeys 30 := by
  decide +kernel

theorem certifiedCoverage30 (b : ℕ) (hb : b ∈ columnCoveredKeys 30) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 30 b z := by
  apply covered_of_column_checks acceptedAt _ column _ checked_keys b hb
  simp only [column, coverageColumnCheck_append, checked_0, Bool.and_true]
