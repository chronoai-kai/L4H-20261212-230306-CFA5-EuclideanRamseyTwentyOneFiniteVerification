import NatCertificate

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 31426995600 =
      [0, 0, 2327925600, 2327925600, 4655851200, 4655851200, 6983776800, 32590958400, 32590958400, 41902660800, 41902660800, 51214363200, 51214363200, 60526065600, 60526065600, 74493619200, 74493619200, 76821544800, 76821544800, 97772875200, 97772875200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 5 31426995600 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 47 5 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 47 5 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 47 5 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 47 5 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 47 5 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 47 5 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 47 5 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 47 5 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 47 5 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 47 5 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 47 5 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 47 5 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 47 5 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 47 5 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 47 5 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 47 5 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 47 5 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 47 5 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 47 5 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 47 5 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 47 5 20 25607181600 = true := by
  decide +kernel

theorem exactSample_47_5 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 47 5 (by decide) 25607181600 31426995600 ?_ witnessGap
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
