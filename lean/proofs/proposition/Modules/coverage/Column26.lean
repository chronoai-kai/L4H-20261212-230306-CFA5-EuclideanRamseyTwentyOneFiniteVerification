import FullIntervalData

private def witnesses_0 : List CoverageWitness :=
  [⟨(26,1),9,(1,4655851200)⟩,
  ⟨(26,3),9,(1,4655851200)⟩,
  ⟨(26,5),9,(1,4655851200)⟩,
  ⟨(26,7),9,(1,4655851200)⟩,
  ⟨(26,9),9,(1,4655851200)⟩,
  ⟨(26,11),9,(1,4655851200)⟩,
  ⟨(26,15),9,(1,4655851200)⟩,
  ⟨(26,17),9,(1,4655851200)⟩,
  ⟨(26,19),9,(1,4655851200)⟩,
  ⟨(26,21),9,(1,4655851200)⟩,
  ⟨(26,23),9,(1,4655851200)⟩,
  ⟨(26,25),9,(1,4655851200)⟩,
  ⟨(26,27),9,(1,4655851200)⟩,
  ⟨(26,29),9,(1,4655851200)⟩,
  ⟨(26,31),9,(1,4655851200)⟩,
  ⟨(26,33),9,(1,4655851200)⟩,
  ⟨(26,35),9,(1,4655851200)⟩,
  ⟨(26,37),9,(1,4655851200)⟩,
  ⟨(26,41),9,(1,4655851200)⟩,
  ⟨(26,43),9,(1,4655851200)⟩]

private theorem checked_0 : coverageColumnCheck acceptedAt 26 witnesses_0 = true := by
  decide +kernel

private def witnesses_1 : List CoverageWitness :=
  [⟨(26,45),9,(1,4655851200)⟩,
  ⟨(26,47),9,(1,4655851200)⟩,
  ⟨(26,49),9,(1,4655851200)⟩,
  ⟨(26,51),9,(1,4655851200)⟩,
  ⟨(26,53),9,(1,4655851200)⟩,
  ⟨(26,55),9,(1,4655851200)⟩,
  ⟨(26,57),9,(1,4655851200)⟩,
  ⟨(26,59),9,(1,4655851200)⟩,
  ⟨(26,61),9,(1,4655851200)⟩,
  ⟨(26,63),9,(1,4655851200)⟩,
  ⟨(26,67),9,(1,4655851200)⟩,
  ⟨(26,69),9,(1,4655851200)⟩,
  ⟨(26,71),9,(1,4655851200)⟩,
  ⟨(26,73),9,(1,4655851200)⟩,
  ⟨(26,75),9,(1,4655851200)⟩,
  ⟨(26,77),9,(1,4655851200)⟩,
  ⟨(26,79),9,(1,4655851200)⟩,
  ⟨(26,81),9,(1,4655851200)⟩,
  ⟨(26,83),9,(1,4655851200)⟩,
  ⟨(26,85),9,(1,4655851200)⟩]

private theorem checked_1 : coverageColumnCheck acceptedAt 26 witnesses_1 = true := by
  decide +kernel

private def witnesses_2 : List CoverageWitness :=
  [⟨(26,87),9,(1,4655851200)⟩,
  ⟨(26,89),9,(1,4655851200)⟩,
  ⟨(26,93),9,(1,4655851200)⟩,
  ⟨(26,95),9,(1,4655851200)⟩,
  ⟨(26,97),9,(1,4655851200)⟩,
  ⟨(26,99),9,(1,4655851200)⟩,
  ⟨(26,101),9,(1,4655851200)⟩,
  ⟨(26,103),9,(1,4655851200)⟩,
  ⟨(26,105),9,(1,4655851200)⟩,
  ⟨(26,107),9,(1,4655851200)⟩,
  ⟨(26,109),9,(1,4655851200)⟩,
  ⟨(26,111),9,(1,4655851200)⟩]

private theorem checked_2 : coverageColumnCheck acceptedAt 26 witnesses_2 = true := by
  decide +kernel

private def column : List CoverageWitness := witnesses_0 ++ witnesses_1 ++ witnesses_2

private theorem checked_keys : (column.map (fun w => w.pair.2)).toFinset =
    columnCoveredKeys 26 := by
  decide +kernel

theorem certifiedCoverage26 (b : ℕ) (hb : b ∈ columnCoveredKeys 26) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 26 b z := by
  apply covered_of_column_checks acceptedAt _ column _ checked_keys b hb
  simp only [column, coverageColumnCheck_append, checked_0, checked_1, checked_2, Bool.and_true]
