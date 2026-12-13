import NatCertificate

private theorem witnessPoints :
    intSortedPoints (25 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 10974506400 =
      [0, 465585120, 532097280, 3126071520, 4955155920, 5354228880, 18989221680, 18989221680, 19255270320, 24942060000, 25407645120, 27436266000, 27569290320, 30296288880, 33455616480, 41769636480, 42102197280, 44064306000, 46525255920, 53010191520, 53209728000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 25 3 10974506400 = 13634992800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 25 3 0 13634992800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 25 3 1 13634992800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 25 3 2 13634992800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 25 3 3 13634992800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 25 3 4 13634992800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 25 3 5 13634992800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 25 3 6 13634992800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 25 3 7 13634992800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 25 3 8 13634992800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 25 3 9 13634992800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 25 3 10 13634992800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 25 3 11 13634992800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 25 3 12 13634992800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 25 3 13 13634992800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 25 3 14 13634992800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 25 3 15 13634992800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 25 3 16 13634992800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 25 3 17 13634992800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 25 3 18 13634992800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 25 3 19 13634992800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 25 3 20 13634992800 = true := by
  decide +kernel

theorem exactSample_25_3 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((13634992800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 25 3 (by decide) 13634992800 10974506400 ?_ witnessGap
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
