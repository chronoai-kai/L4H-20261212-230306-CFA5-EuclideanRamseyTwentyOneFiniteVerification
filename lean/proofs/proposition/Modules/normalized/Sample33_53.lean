import NatCertificate

private theorem witnessPoints :
    intSortedPoints (33 * maximumGapScale : ℕ) 21
      (53 * (maximumGapScale / 10) : ℕ) 46325719440 =
      [0, 1396755360, 1396755360, 6052606560, 8380532160, 11639628000, 18157819680, 18157819680, 25607181600, 43299416160, 43299416160, 46092926880, 48886437600, 53542288800, 57266969760, 62853991200, 68906597760, 69837768000, 69837768000, 71700108480, 74493619200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 33 53 46325719440 = 17692234560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 33 53 0 17692234560 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 33 53 1 17692234560 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 33 53 2 17692234560 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 33 53 3 17692234560 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 33 53 4 17692234560 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 33 53 5 17692234560 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 33 53 6 17692234560 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 33 53 7 17692234560 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 33 53 8 17692234560 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 33 53 9 17692234560 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 33 53 10 17692234560 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 33 53 11 17692234560 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 33 53 12 17692234560 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 33 53 13 17692234560 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 33 53 14 17692234560 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 33 53 15 17692234560 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 33 53 16 17692234560 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 33 53 17 17692234560 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 33 53 18 17692234560 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 33 53 19 17692234560 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 33 53 20 17692234560 = true := by
  decide +kernel

theorem exactSample_33_53 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ)/10) =
      ((17692234560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 33 53 (by decide) 17692234560 46325719440 ?_ witnessGap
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
