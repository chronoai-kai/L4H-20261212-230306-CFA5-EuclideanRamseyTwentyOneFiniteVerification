import NatCertificate

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (99 * (maximumGapScale / 10) : ℕ) 4112668560 =
      [0, 11639628000, 43920196320, 43920196320, 47800072320, 52766313600, 53231898720, 68906597760, 79770250560, 80701420800, 92961828960, 93117024000, 95910534720, 96220924800, 107860552800, 108481332960, 116861865120, 117172255200, 117637840320, 124932007200, 140917096320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 99 4112668560 = 32280568320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 62 99 0 32280568320 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 62 99 1 32280568320 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 62 99 2 32280568320 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 62 99 3 32280568320 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 62 99 4 32280568320 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 62 99 5 32280568320 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 62 99 6 32280568320 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 62 99 7 32280568320 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 62 99 8 32280568320 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 62 99 9 32280568320 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 62 99 10 32280568320 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 62 99 11 32280568320 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 62 99 12 32280568320 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 62 99 13 32280568320 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 62 99 14 32280568320 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 62 99 15 32280568320 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 62 99 16 32280568320 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 62 99 17 32280568320 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 62 99 18 32280568320 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 62 99 19 32280568320 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 62 99 20 32280568320 = true := by
  decide +kernel

theorem exactSample_62_99 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((99 : ℕ) : ℝ)/10) =
      ((32280568320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 62 99 (by decide) 32280568320 4112668560 ?_ witnessGap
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
