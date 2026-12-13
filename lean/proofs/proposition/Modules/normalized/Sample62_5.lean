import NatCertificate

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 48886437600 =
      [0, 0, 15131516400, 15131516400, 33754921200, 33754921200, 41902660800, 41902660800, 43066623600, 43066623600, 74493619200, 74493619200, 94280986800, 94280986800, 97772875200, 97772875200, 111740428800, 111740428800, 116396280000, 131527796400, 131527796400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 5 48886437600 = 31426995600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 62 5 0 31426995600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 62 5 1 31426995600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 62 5 2 31426995600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 62 5 3 31426995600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 62 5 4 31426995600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 62 5 5 31426995600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 62 5 6 31426995600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 62 5 7 31426995600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 62 5 8 31426995600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 62 5 9 31426995600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 62 5 10 31426995600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 62 5 11 31426995600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 62 5 12 31426995600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 62 5 13 31426995600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 62 5 14 31426995600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 62 5 15 31426995600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 62 5 16 31426995600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 62 5 17 31426995600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 62 5 18 31426995600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 62 5 19 31426995600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 62 5 20 31426995600 = true := by
  decide +kernel

theorem exactSample_62_5 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((31426995600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 62 5 (by decide) 31426995600 48886437600 ?_ witnessGap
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
