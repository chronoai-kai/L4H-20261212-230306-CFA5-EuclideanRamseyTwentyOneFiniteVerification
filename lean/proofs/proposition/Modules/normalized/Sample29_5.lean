import NatCertificate

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 31039008000 =
      [0, 0, 775975200, 2715913200, 7371764400, 9311702400, 12415603200, 13579566000, 14743528800, 15131516400, 15519504000, 18235417200, 31426995600, 31426995600, 35306871600, 41902660800, 45782536800, 57810152400, 59750090400, 61302040800, 63241978800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 5 31039008000 = 13191578400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 29 5 0 13191578400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 29 5 1 13191578400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 29 5 2 13191578400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 29 5 3 13191578400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 29 5 4 13191578400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 29 5 5 13191578400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 29 5 6 13191578400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 29 5 7 13191578400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 29 5 8 13191578400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 29 5 9 13191578400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 29 5 10 13191578400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 29 5 11 13191578400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 29 5 12 13191578400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 29 5 13 13191578400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 29 5 14 13191578400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 29 5 15 13191578400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 29 5 16 13191578400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 29 5 17 13191578400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 29 5 18 13191578400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 29 5 19 13191578400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 29 5 20 13191578400 = true := by
  decide +kernel

theorem exactSample_29_5 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((13191578400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 29 5 (by decide) 13191578400 31039008000 ?_ witnessGap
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
