import NatCertificate

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 31944312400 =
      [0, 103463360, 2871108240, 5949143200, 6104338240, 7371764400, 11872420560, 12777724960, 15778162400, 16321345040, 17821563760, 17950892960, 18002624640, 20666806160, 20666806160, 31168337200, 33522128640, 39471271840, 42523440960, 44515110640, 52016204240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 4 31944312400 = 10501531040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 23 4 0 10501531040 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 23 4 1 10501531040 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 23 4 2 10501531040 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 23 4 3 10501531040 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 23 4 4 10501531040 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 23 4 5 10501531040 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 23 4 6 10501531040 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 23 4 7 10501531040 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 23 4 8 10501531040 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 23 4 9 10501531040 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 23 4 10 10501531040 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 23 4 11 10501531040 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 23 4 12 10501531040 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 23 4 13 10501531040 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 23 4 14 10501531040 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 23 4 15 10501531040 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 23 4 16 10501531040 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 23 4 17 10501531040 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 23 4 18 10501531040 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 23 4 19 10501531040 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 23 4 20 10501531040 = true := by
  decide +kernel

theorem exactSample_23_4 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((10501531040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 23 4 (by decide) 10501531040 31944312400 ?_ witnessGap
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
