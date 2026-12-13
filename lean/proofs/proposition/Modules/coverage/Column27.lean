import FullIntervalData

private def witnesses_0 : List CoverageWitness :=
  [⟨(27,1),9,(1,4655851200)⟩,
  ⟨(27,2),9,(1,4655851200)⟩,
  ⟨(27,4),9,(1,4655851200)⟩,
  ⟨(27,5),9,(1,4655851200)⟩,
  ⟨(27,7),9,(1,4655851200)⟩,
  ⟨(27,8),9,(1,4655851200)⟩,
  ⟨(27,10),9,(1,4655851200)⟩,
  ⟨(27,11),9,(1,4655851200)⟩,
  ⟨(27,13),9,(1,4655851200)⟩,
  ⟨(27,14),9,(1,4655851200)⟩,
  ⟨(27,16),9,(1,4655851200)⟩,
  ⟨(27,17),9,(1,4655851200)⟩,
  ⟨(27,19),9,(1,4655851200)⟩,
  ⟨(27,20),9,(1,4655851200)⟩,
  ⟨(27,22),9,(1,4655851200)⟩,
  ⟨(27,23),9,(1,4655851200)⟩,
  ⟨(27,25),9,(1,4655851200)⟩,
  ⟨(27,26),9,(1,4655851200)⟩,
  ⟨(27,28),9,(1,4655851200)⟩,
  ⟨(27,29),9,(1,4655851200)⟩]

private theorem checked_0 : coverageColumnCheck acceptedAt 27 witnesses_0 = true := by
  decide +kernel

private def witnesses_1 : List CoverageWitness :=
  [⟨(27,31),9,(1,4655851200)⟩,
  ⟨(27,32),9,(1,4655851200)⟩,
  ⟨(27,34),9,(1,4655851200)⟩,
  ⟨(27,35),9,(1,4655851200)⟩,
  ⟨(27,37),9,(1,4655851200)⟩,
  ⟨(27,38),9,(1,4655851200)⟩,
  ⟨(27,40),9,(1,4655851200)⟩,
  ⟨(27,41),9,(1,4655851200)⟩,
  ⟨(27,43),9,(1,4655851200)⟩,
  ⟨(27,44),9,(1,4655851200)⟩,
  ⟨(27,46),9,(1,4655851200)⟩,
  ⟨(27,47),9,(1,4655851200)⟩,
  ⟨(27,49),9,(1,4655851200)⟩,
  ⟨(27,50),9,(1,4655851200)⟩,
  ⟨(27,52),9,(1,4655851200)⟩,
  ⟨(27,53),9,(1,4655851200)⟩,
  ⟨(27,55),9,(1,4655851200)⟩,
  ⟨(27,56),9,(1,4655851200)⟩,
  ⟨(27,58),9,(1,4655851200)⟩,
  ⟨(27,59),9,(1,4655851200)⟩]

private theorem checked_1 : coverageColumnCheck acceptedAt 27 witnesses_1 = true := by
  decide +kernel

private def witnesses_2 : List CoverageWitness :=
  [⟨(27,61),9,(1,4655851200)⟩,
  ⟨(27,62),9,(1,4655851200)⟩,
  ⟨(27,64),9,(1,4655851200)⟩,
  ⟨(27,65),9,(1,4655851200)⟩,
  ⟨(27,67),9,(1,4655851200)⟩,
  ⟨(27,68),9,(1,4655851200)⟩,
  ⟨(27,70),9,(1,4655851200)⟩,
  ⟨(27,71),9,(1,4655851200)⟩,
  ⟨(27,73),9,(1,4655851200)⟩,
  ⟨(27,74),9,(1,4655851200)⟩,
  ⟨(27,76),9,(1,4655851200)⟩,
  ⟨(27,77),9,(1,4655851200)⟩,
  ⟨(27,79),9,(1,4655851200)⟩,
  ⟨(27,80),9,(1,4655851200)⟩,
  ⟨(27,82),9,(1,4655851200)⟩,
  ⟨(27,83),9,(1,4655851200)⟩,
  ⟨(27,85),9,(1,4655851200)⟩,
  ⟨(27,86),9,(1,4655851200)⟩,
  ⟨(27,88),9,(1,4655851200)⟩,
  ⟨(27,89),9,(1,4655851200)⟩]

private theorem checked_2 : coverageColumnCheck acceptedAt 27 witnesses_2 = true := by
  decide +kernel

private def witnesses_3 : List CoverageWitness :=
  [⟨(27,91),9,(1,4655851200)⟩,
  ⟨(27,92),9,(1,4655851200)⟩,
  ⟨(27,94),9,(1,4655851200)⟩,
  ⟨(27,95),9,(1,4655851200)⟩]

private theorem checked_3 : coverageColumnCheck acceptedAt 27 witnesses_3 = true := by
  decide +kernel

private def column : List CoverageWitness := witnesses_0 ++ witnesses_1 ++ witnesses_2 ++ witnesses_3

private theorem checked_keys : (column.map (fun w => w.pair.2)).toFinset =
    columnCoveredKeys 27 := by
  decide +kernel

theorem certifiedCoverage27 (b : ℕ) (hb : b ∈ columnCoveredKeys 27) :
    ∃ z ∈ tableAllIntervals acceptedAt, rationalIntervalCovers 27 b z := by
  apply covered_of_column_checks acceptedAt _ column _ checked_keys b hb
  simp only [column, coverageColumnCheck_append, checked_0, checked_1, checked_2, checked_3, Bool.and_true]
