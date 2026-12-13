import NatCertificate

private theorem witnessPoints :
    intSortedPoints (11 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 3558400560 =
      [0, 266048640, 332560800, 598609440, 1995364800, 1995364800, 6983776800, 7648898400, 7848434880, 9511238880, 11506603680, 12836846880, 14167090080, 14898723840, 14965236000, 16827576480, 17559210240, 17958283200, 21483427680, 21815988480, 22281573600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 11 1 3558400560 = 4988412000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 11 1 0 4988412000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 11 1 1 4988412000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 11 1 2 4988412000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 11 1 3 4988412000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 11 1 4 4988412000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 11 1 5 4988412000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 11 1 6 4988412000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 11 1 7 4988412000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 11 1 8 4988412000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 11 1 9 4988412000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 11 1 10 4988412000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 11 1 11 4988412000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 11 1 12 4988412000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 11 1 13 4988412000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 11 1 14 4988412000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 11 1 15 4988412000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 11 1 16 4988412000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 11 1 17 4988412000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 11 1 18 4988412000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 11 1 19 4988412000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 11 1 20 4988412000 = true := by
  decide +kernel

theorem exactSample_11_1 :
    ramseyMaxGap ((11 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((4988412000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 11 1 (by decide) 4988412000 3558400560 ?_ witnessGap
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
