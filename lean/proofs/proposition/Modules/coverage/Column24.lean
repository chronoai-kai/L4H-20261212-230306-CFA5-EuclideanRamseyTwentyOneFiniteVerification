import FullIntervalData

private def witnesses_0 : List CoverageWitness :=
  [⟨(24,1),9,(1,4655851200)⟩,
  ⟨(24,5),9,(1,4655851200)⟩,
  ⟨(24,7),9,(1,4655851200)⟩,
  ⟨(24,11),9,(1,4655851200)⟩,
  ⟨(24,13),9,(1,4655851200)⟩,
  ⟨(24,17),9,(1,4655851200)⟩,
  ⟨(24,19),9,(1,4655851200)⟩,
  ⟨(24,23),9,(1,4655851200)⟩,
  ⟨(24,25),9,(1,4655851200)⟩,
  ⟨(24,29),9,(1,4655851200)⟩,
  ⟨(24,31),9,(1,4655851200)⟩,
  ⟨(24,35),9,(1,4655851200)⟩,
  ⟨(24,37),9,(1,4655851200)⟩,
  ⟨(24,41),9,(1,4655851200)⟩,
  ⟨(24,43),9,(1,4655851200)⟩,
  ⟨(24,47),9,(1,4655851200)⟩,
  ⟨(24,49),9,(1,4655851200)⟩,
  ⟨(24,53),9,(1,4655851200)⟩,
  ⟨(24,55),9,(1,4655851200)⟩,
  ⟨(24,59),9,(1,4655851200)⟩]

private theorem checked_0 : coverageColumnCheck acceptedAt 24 witnesses_0 = true := by
  decide +kernel

private def witnesses_1 : List CoverageWitness :=
  [⟨(24,61),9,(1,4655851200)⟩,
  ⟨(24,65),9,(1,4655851200)⟩,
  ⟨(24,67),9,(1,4655851200)⟩,
  ⟨(24,71),9,(1,4655851200)⟩,
  ⟨(24,73),9,(1,4655851200)⟩,
  ⟨(24,77),9,(1,4655851200)⟩,
  ⟨(24,79),9,(1,4655851200)⟩,
  ⟨(24,83),9,(1,4655851200)⟩,
  ⟨(24,85),9,(1,4655851200)⟩,
  ⟨(24,89),9,(1,4655851200)⟩,
  ⟨(24,91),9,(1,4655851200)⟩,
  ⟨(24,95),9,(1,4655851200)⟩,
  ⟨(24,97),9,(1,4655851200)⟩,
  ⟨(24,101),9,(1,4655851200)⟩,
  ⟨(24,103),9,(1,4655851200)⟩,
  ⟨(24,107),9,(1,4655851200)⟩,
  ⟨(24,109),9,(1,4655851200)⟩,
  ⟨(24,113),9,(1,4655851200)⟩,
  ⟨(24,115),9,(1,4655851200)⟩,
  ⟨(24,119),9,(1,4655851200)⟩]

private theorem checked_1 : coverageColumnCheck acceptedAt 24 witnesses_1 = true := by
  decide +kernel

private def witnesses_2 : List CoverageWitness :=
  [⟨(24,121),9,(1,4655851200)⟩,
  ⟨(24,125),9,(1,4655851200)⟩,
  ⟨(24,127),9,(1,4655851200)⟩,
  ⟨(24,131),9,(1,4655851200)⟩,
  ⟨(24,133),9,(1,4655851200)⟩,
  ⟨(24,137),9,(1,4655851200)⟩,
  ⟨(24,139),9,(1,4655851200)⟩,
  ⟨(24,143),9,(1,4655851200)⟩]

private theorem checked_2 : coverageColumnCheck acceptedAt 24 witnesses_2 = true := by
  decide +kernel

private def column : List CoverageWitness := witnesses_0 ++ witnesses_1 ++ witnesses_2

private theorem checked_keys : (column.map (fun w => w.pair.2)).toFinset =
    columnCoveredKeys 24 := by
  decide +kernel

theorem certifiedCoverage24 (b : ℕ) (hb : b ∈ columnCoveredKeys 24) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 24 b z := by
  apply covered_of_column_checks acceptedAt _ column _ checked_keys b hb
  simp only [column, coverageColumnCheck_append, checked_0, checked_1, checked_2, Bool.and_true]
