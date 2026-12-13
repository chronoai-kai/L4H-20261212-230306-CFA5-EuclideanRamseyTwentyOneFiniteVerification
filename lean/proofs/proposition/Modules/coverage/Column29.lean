import FullIntervalData

private def witnesses_0 : List CoverageWitness :=
  [⟨(29,1),9,(1,4655851200)⟩,
  ⟨(29,2),9,(1,4655851200)⟩,
  ⟨(29,3),9,(1,4655851200)⟩,
  ⟨(29,4),9,(1,4655851200)⟩,
  ⟨(29,5),9,(1,4655851200)⟩,
  ⟨(29,6),9,(1,4655851200)⟩,
  ⟨(29,7),9,(1,4655851200)⟩,
  ⟨(29,8),9,(1,4655851200)⟩,
  ⟨(29,9),9,(1,4655851200)⟩,
  ⟨(29,10),9,(1,4655851200)⟩,
  ⟨(29,11),9,(1,4655851200)⟩,
  ⟨(29,12),9,(1,4655851200)⟩,
  ⟨(29,13),9,(1,4655851200)⟩,
  ⟨(29,14),9,(1,4655851200)⟩,
  ⟨(29,15),9,(1,4655851200)⟩,
  ⟨(29,16),9,(1,4655851200)⟩,
  ⟨(29,17),9,(1,4655851200)⟩,
  ⟨(29,18),9,(1,4655851200)⟩,
  ⟨(29,19),9,(1,4655851200)⟩,
  ⟨(29,20),9,(1,4655851200)⟩]

private theorem checked_0 : coverageColumnCheck acceptedAt 29 witnesses_0 = true := by
  decide +kernel

private def witnesses_1 : List CoverageWitness :=
  [⟨(29,21),9,(1,4655851200)⟩,
  ⟨(29,22),9,(1,4655851200)⟩,
  ⟨(29,23),9,(1,4655851200)⟩,
  ⟨(29,24),9,(1,4655851200)⟩,
  ⟨(29,25),9,(1,4655851200)⟩,
  ⟨(29,26),9,(1,4655851200)⟩,
  ⟨(29,27),9,(1,4655851200)⟩,
  ⟨(29,28),9,(1,4655851200)⟩,
  ⟨(29,30),9,(1,4655851200)⟩,
  ⟨(29,31),9,(1,4655851200)⟩,
  ⟨(29,32),9,(1,4655851200)⟩,
  ⟨(29,33),9,(1,4655851200)⟩,
  ⟨(29,34),9,(1,4655851200)⟩,
  ⟨(29,35),9,(1,4655851200)⟩,
  ⟨(29,36),9,(1,4655851200)⟩,
  ⟨(29,37),9,(1,4655851200)⟩,
  ⟨(29,38),9,(1,4655851200)⟩,
  ⟨(29,39),9,(1,4655851200)⟩,
  ⟨(29,40),9,(1,4655851200)⟩,
  ⟨(29,41),9,(1,4655851200)⟩]

private theorem checked_1 : coverageColumnCheck acceptedAt 29 witnesses_1 = true := by
  decide +kernel

private def witnesses_2 : List CoverageWitness :=
  [⟨(29,42),9,(1,4655851200)⟩,
  ⟨(29,43),9,(1,4655851200)⟩,
  ⟨(29,44),9,(1,4655851200)⟩,
  ⟨(29,45),9,(1,4655851200)⟩,
  ⟨(29,46),9,(1,4655851200)⟩,
  ⟨(29,47),9,(1,4655851200)⟩,
  ⟨(29,48),9,(1,4655851200)⟩,
  ⟨(29,49),9,(1,4655851200)⟩,
  ⟨(29,50),9,(1,4655851200)⟩,
  ⟨(29,51),9,(1,4655851200)⟩,
  ⟨(29,52),9,(1,4655851200)⟩,
  ⟨(29,53),9,(1,4655851200)⟩,
  ⟨(29,54),9,(1,4655851200)⟩,
  ⟨(29,55),9,(1,4655851200)⟩,
  ⟨(29,56),9,(1,4655851200)⟩,
  ⟨(29,57),9,(1,4655851200)⟩,
  ⟨(29,59),9,(1,4655851200)⟩,
  ⟨(29,60),9,(1,4655851200)⟩,
  ⟨(29,61),9,(1,4655851200)⟩,
  ⟨(29,62),9,(1,4655851200)⟩]

private theorem checked_2 : coverageColumnCheck acceptedAt 29 witnesses_2 = true := by
  decide +kernel

private def witnesses_3 : List CoverageWitness :=
  [⟨(29,63),9,(1,4655851200)⟩]

private theorem checked_3 : coverageColumnCheck acceptedAt 29 witnesses_3 = true := by
  decide +kernel

private def column : List CoverageWitness := witnesses_0 ++ witnesses_1 ++ witnesses_2 ++ witnesses_3

private theorem checked_keys : (column.map (fun w => w.pair.2)).toFinset =
    columnCoveredKeys 29 := by
  decide +kernel

theorem certifiedCoverage29 (b : ℕ) (hb : b ∈ columnCoveredKeys 29) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 29 b z := by
  apply covered_of_column_checks acceptedAt _ column _ checked_keys b hb
  simp only [column, coverageColumnCheck_append, checked_0, checked_1, checked_2, checked_3, Bool.and_true]
