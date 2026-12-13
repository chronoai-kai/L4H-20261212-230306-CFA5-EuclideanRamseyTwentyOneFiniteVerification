import NatCertificate

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (17 * (maximumGapScale / 10) : ℕ) 21649708080 =
      [0, 2327925600, 2327925600, 4190266080, 4190266080, 8380532160, 8380532160, 16295479200, 16295479200, 41902660800, 41902660800, 45627341760, 45627341760, 59594895360, 59594895360, 73562448960, 73562448960, 79149470400, 79149470400, 97307290080, 97307290080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 17 21649708080 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 45 17 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 45 17 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 45 17 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 45 17 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 45 17 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 45 17 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 45 17 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 45 17 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 45 17 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 45 17 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 45 17 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 45 17 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 45 17 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 45 17 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 45 17 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 45 17 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 45 17 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 45 17 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 45 17 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 45 17 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 45 17 20 25607181600 = true := by
  decide +kernel

theorem exactSample_45_17 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((17 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 45 17 (by decide) 25607181600 21649708080 ?_ witnessGap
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
