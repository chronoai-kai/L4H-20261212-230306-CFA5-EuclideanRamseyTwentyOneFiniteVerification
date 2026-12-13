import NatCertificate

private theorem witnessPoints :
    intSortedPoints (39 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 53154301200 =
      [0, 2017535520, 3414290880, 7449361920, 10087677600, 15209113920, 16295479200, 25141596480, 25917571680, 31814983200, 32280568320, 33677323680, 35229274080, 35384469120, 36005249280, 36005249280, 56646189600, 58663725120, 68751402720, 76355959680, 78063105120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 39 7 53154301200 = 20640940320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 39 7 0 20640940320 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 39 7 1 20640940320 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 39 7 2 20640940320 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 39 7 3 20640940320 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 39 7 4 20640940320 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 39 7 5 20640940320 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 39 7 6 20640940320 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 39 7 7 20640940320 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 39 7 8 20640940320 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 39 7 9 20640940320 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 39 7 10 20640940320 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 39 7 11 20640940320 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 39 7 12 20640940320 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 39 7 13 20640940320 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 39 7 14 20640940320 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 39 7 15 20640940320 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 39 7 16 20640940320 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 39 7 17 20640940320 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 39 7 18 20640940320 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 39 7 19 20640940320 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 39 7 20 20640940320 = true := by
  decide +kernel

theorem exactSample_39_7 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((20640940320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 39 7 (by decide) 20640940320 53154301200 ?_ witnessGap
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
