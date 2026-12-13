import NatCertificate

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 25274620800 =
      [0, 1862340480, 2128389120, 7848434880, 11672884080, 13269175920, 44529891120, 44529891120, 45594085680, 57865579200, 59727919680, 64350514800, 64882612080, 71134755120, 77952251520, 97240777920, 98571021120, 102927567600, 108115516080, 123579593280, 124377739200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 7 25274620800 = 31260715200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 58 7 0 31260715200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 58 7 1 31260715200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 58 7 2 31260715200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 58 7 3 31260715200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 58 7 4 31260715200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 58 7 5 31260715200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 58 7 6 31260715200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 58 7 7 31260715200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 58 7 8 31260715200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 58 7 9 31260715200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 58 7 10 31260715200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 58 7 11 31260715200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 58 7 12 31260715200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 58 7 13 31260715200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 58 7 14 31260715200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 58 7 15 31260715200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 58 7 16 31260715200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 58 7 17 31260715200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 58 7 18 31260715200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 58 7 19 31260715200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 58 7 20 31260715200 = true := by
  decide +kernel

theorem exactSample_58_7 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((31260715200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 58 7 (by decide) 31260715200 25274620800 ?_ witnessGap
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
