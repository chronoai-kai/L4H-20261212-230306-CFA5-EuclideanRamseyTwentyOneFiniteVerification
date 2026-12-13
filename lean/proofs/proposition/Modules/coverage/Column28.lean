import FullIntervalData

private def witnesses_0 : List CoverageWitness :=
  [⟨(28,1),9,(1,4655851200)⟩,
  ⟨(28,3),9,(1,4655851200)⟩,
  ⟨(28,5),9,(1,4655851200)⟩,
  ⟨(28,9),9,(1,4655851200)⟩,
  ⟨(28,11),9,(1,4655851200)⟩,
  ⟨(28,13),9,(1,4655851200)⟩,
  ⟨(28,15),9,(1,4655851200)⟩,
  ⟨(28,17),9,(1,4655851200)⟩,
  ⟨(28,19),9,(1,4655851200)⟩,
  ⟨(28,23),9,(1,4655851200)⟩,
  ⟨(28,25),9,(1,4655851200)⟩,
  ⟨(28,27),9,(1,4655851200)⟩,
  ⟨(28,29),9,(1,4655851200)⟩,
  ⟨(28,31),9,(1,4655851200)⟩,
  ⟨(28,33),9,(1,4655851200)⟩,
  ⟨(28,37),9,(1,4655851200)⟩,
  ⟨(28,39),9,(1,4655851200)⟩,
  ⟨(28,41),9,(1,4655851200)⟩,
  ⟨(28,43),9,(1,4655851200)⟩,
  ⟨(28,45),9,(1,4655851200)⟩]

private theorem checked_0 : coverageColumnCheck acceptedAt 28 witnesses_0 = true := by
  decide +kernel

private def witnesses_1 : List CoverageWitness :=
  [⟨(28,47),9,(1,4655851200)⟩,
  ⟨(28,51),9,(1,4655851200)⟩,
  ⟨(28,53),9,(1,4655851200)⟩,
  ⟨(28,55),9,(1,4655851200)⟩,
  ⟨(28,57),9,(1,4655851200)⟩,
  ⟨(28,59),9,(1,4655851200)⟩,
  ⟨(28,61),9,(1,4655851200)⟩,
  ⟨(28,65),9,(1,4655851200)⟩,
  ⟨(28,67),9,(1,4655851200)⟩,
  ⟨(28,69),9,(1,4655851200)⟩,
  ⟨(28,71),9,(1,4655851200)⟩,
  ⟨(28,73),9,(1,4655851200)⟩,
  ⟨(28,75),9,(1,4655851200)⟩,
  ⟨(28,79),9,(1,4655851200)⟩]

private theorem checked_1 : coverageColumnCheck acceptedAt 28 witnesses_1 = true := by
  decide +kernel

private def column : List CoverageWitness := witnesses_0 ++ witnesses_1

private theorem checked_keys : (column.map (fun w => w.pair.2)).toFinset =
    columnCoveredKeys 28 := by
  decide +kernel

theorem certifiedCoverage28 (b : ℕ) (hb : b ∈ columnCoveredKeys 28) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 28 b z := by
  apply covered_of_column_checks acceptedAt _ column _ checked_keys b hb
  simp only [column, coverageColumnCheck_append, checked_0, checked_1, Bool.and_true]
