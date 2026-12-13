import NatCertificate

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (55 * (maximumGapScale / 10) : ℕ) 15131516400 =
      [0, 0, 2327925600, 4655851200, 4655851200, 6983776800, 6983776800, 11639628000, 11639628000, 32590958400, 32590958400, 34918884000, 34918884000, 41902660800, 41902660800, 51214363200, 51214363200, 58198140000, 58198140000, 79149470400, 79149470400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 55 15131516400 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 37 55 0 20951330400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 37 55 1 20951330400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 37 55 2 20951330400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 37 55 3 20951330400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 37 55 4 20951330400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 37 55 5 20951330400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 37 55 6 20951330400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 37 55 7 20951330400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 37 55 8 20951330400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 37 55 9 20951330400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 37 55 10 20951330400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 37 55 11 20951330400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 37 55 12 20951330400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 37 55 13 20951330400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 37 55 14 20951330400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 37 55 15 20951330400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 37 55 16 20951330400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 37 55 17 20951330400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 37 55 18 20951330400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 37 55 19 20951330400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 37 55 20 20951330400 = true := by
  decide +kernel

theorem exactSample_37_55 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((55 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 37 55 (by decide) 20951330400 15131516400 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
