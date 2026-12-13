import NatCertificate

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (47 * (maximumGapScale / 10) : ℕ) 59096054160 =
      [0, 3658168800, 4655851200, 5986094400, 10575433440, 13568480640, 15098260320, 25407645120, 28932789600, 30396057120, 32923519200, 32923519200, 55138580640, 65780526240, 67775891040, 68108451840, 71301035520, 72830815200, 81410883840, 82408566240, 87796051200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 47 59096054160 = 22215061440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 41 47 0 22215061440 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 41 47 1 22215061440 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 41 47 2 22215061440 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 41 47 3 22215061440 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 41 47 4 22215061440 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 41 47 5 22215061440 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 41 47 6 22215061440 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 41 47 7 22215061440 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 41 47 8 22215061440 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 41 47 9 22215061440 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 41 47 10 22215061440 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 41 47 11 22215061440 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 41 47 12 22215061440 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 41 47 13 22215061440 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 41 47 14 22215061440 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 41 47 15 22215061440 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 41 47 16 22215061440 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 41 47 17 22215061440 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 41 47 18 22215061440 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 41 47 19 22215061440 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 41 47 20 22215061440 = true := by
  decide +kernel

theorem exactSample_41_47 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((47 : ℕ) : ℝ)/10) =
      ((22215061440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 41 47 (by decide) 22215061440 59096054160 ?_ witnessGap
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
