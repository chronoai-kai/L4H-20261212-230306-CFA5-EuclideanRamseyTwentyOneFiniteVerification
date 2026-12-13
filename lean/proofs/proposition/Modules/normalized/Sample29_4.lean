import NatCertificate

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 11406835440 =
      [0, 6983776800, 6983776800, 9544494960, 9544494960, 24443218800, 24443218800, 24908803920, 31892580720, 31892580720, 33056543520, 33056543520, 40971490560, 51679948320, 51679948320, 54706251600, 54706251600, 55171836720, 62853991200, 62853991200, 66578672160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 4 11406835440 = 14898723840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 29 4 0 14898723840 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 29 4 1 14898723840 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 29 4 2 14898723840 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 29 4 3 14898723840 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 29 4 4 14898723840 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 29 4 5 14898723840 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 29 4 6 14898723840 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 29 4 7 14898723840 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 29 4 8 14898723840 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 29 4 9 14898723840 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 29 4 10 14898723840 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 29 4 11 14898723840 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 29 4 12 14898723840 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 29 4 13 14898723840 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 29 4 14 14898723840 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 29 4 15 14898723840 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 29 4 16 14898723840 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 29 4 17 14898723840 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 29 4 18 14898723840 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 29 4 19 14898723840 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 29 4 20 14898723840 = true := by
  decide +kernel

theorem exactSample_29_4 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((14898723840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 29 4 (by decide) 14898723840 11406835440 ?_ witnessGap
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
