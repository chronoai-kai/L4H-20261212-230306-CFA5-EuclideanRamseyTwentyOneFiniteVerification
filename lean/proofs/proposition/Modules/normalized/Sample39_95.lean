import NatCertificate

private theorem witnessPoints :
    intSortedPoints (39 * maximumGapScale : ℕ) 21
      (95 * (maximumGapScale / 10) : ℕ) 10475665200 =
      [0, 0, 20951330400, 23279256000, 23279256000, 23279256000, 30263032800, 30263032800, 41902660800, 41902660800, 44230586400, 44230586400, 48886437600, 48886437600, 58198140000, 58198140000, 58198140000, 58198140000, 72165693600, 72165693600, 79149470400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 39 95 10475665200 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 39 95 0 20951330400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 39 95 1 20951330400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 39 95 2 20951330400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 39 95 3 20951330400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 39 95 4 20951330400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 39 95 5 20951330400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 39 95 6 20951330400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 39 95 7 20951330400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 39 95 8 20951330400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 39 95 9 20951330400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 39 95 10 20951330400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 39 95 11 20951330400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 39 95 12 20951330400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 39 95 13 20951330400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 39 95 14 20951330400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 39 95 15 20951330400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 39 95 16 20951330400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 39 95 17 20951330400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 39 95 18 20951330400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 39 95 19 20951330400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 39 95 20 20951330400 = true := by
  decide +kernel

theorem exactSample_39_95 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 39 95 (by decide) 20951330400 10475665200 ?_ witnessGap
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
