import NatCertificate

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 12803590800 =
      [0, 0, 2327925600, 2327925600, 6983776800, 6983776800, 23279256000, 23279256000, 25607181600, 25607181600, 39574735200, 39574735200, 41902660800, 41902660800, 44230586400, 51214363200, 51214363200, 58198140000, 58198140000, 69837768000, 69837768000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 5 12803590800 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 31 5 0 16295479200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 31 5 1 16295479200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 31 5 2 16295479200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 31 5 3 16295479200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 31 5 4 16295479200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 31 5 5 16295479200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 31 5 6 16295479200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 31 5 7 16295479200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 31 5 8 16295479200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 31 5 9 16295479200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 31 5 10 16295479200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 31 5 11 16295479200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 31 5 12 16295479200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 31 5 13 16295479200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 31 5 14 16295479200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 31 5 15 16295479200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 31 5 16 16295479200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 31 5 17 16295479200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 31 5 18 16295479200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 31 5 19 16295479200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 31 5 20 16295479200 = true := by
  decide +kernel

theorem exactSample_31_5 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 31 5 (by decide) 16295479200 12803590800 ?_ witnessGap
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
