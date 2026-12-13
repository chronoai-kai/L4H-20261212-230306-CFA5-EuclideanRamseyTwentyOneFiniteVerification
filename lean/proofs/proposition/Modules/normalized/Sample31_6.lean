import NatCertificate

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 41382300960 =
      [0, 2711348640, 3149546400, 7613686080, 8490081600, 12543410880, 12872059200, 19581962400, 19801061280, 23827003200, 23936552640, 25278533280, 28619791200, 29386637280, 29386637280, 46832385600, 47489682240, 55979763840, 56965708800, 62251469280, 62799216480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 6 41382300960 = 17445748320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 31 6 0 17445748320 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 31 6 1 17445748320 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 31 6 2 17445748320 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 31 6 3 17445748320 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 31 6 4 17445748320 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 31 6 5 17445748320 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 31 6 6 17445748320 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 31 6 7 17445748320 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 31 6 8 17445748320 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 31 6 9 17445748320 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 31 6 10 17445748320 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 31 6 11 17445748320 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 31 6 12 17445748320 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 31 6 13 17445748320 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 31 6 14 17445748320 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 31 6 15 17445748320 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 31 6 16 17445748320 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 31 6 17 17445748320 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 31 6 18 17445748320 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 31 6 19 17445748320 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 31 6 20 17445748320 = true := by
  decide +kernel

theorem exactSample_31_6 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((17445748320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 31 6 (by decide) 17445748320 41382300960 ?_ witnessGap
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
