import NatCertificate

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (73 * (maximumGapScale / 10) : ℕ) 8147739600 =
      [0, 1862340480, 1862340480, 19088989920, 19088989920, 53076703680, 53076703680, 60060480480, 60991650720, 60991650720, 95444949600, 95444949600, 111274843680, 111740428800, 111740428800, 119189790720, 120586546080, 120586546080, 128501493120, 137813195520, 137813195520] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 73 8147739600 = 34453298880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 62 73 0 34453298880 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 62 73 1 34453298880 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 62 73 2 34453298880 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 62 73 3 34453298880 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 62 73 4 34453298880 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 62 73 5 34453298880 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 62 73 6 34453298880 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 62 73 7 34453298880 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 62 73 8 34453298880 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 62 73 9 34453298880 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 62 73 10 34453298880 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 62 73 11 34453298880 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 62 73 12 34453298880 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 62 73 13 34453298880 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 62 73 14 34453298880 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 62 73 15 34453298880 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 62 73 16 34453298880 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 62 73 17 34453298880 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 62 73 18 34453298880 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 62 73 19 34453298880 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 62 73 20 34453298880 = true := by
  decide +kernel

theorem exactSample_62_73 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((73 : ℕ) : ℝ)/10) =
      ((34453298880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 62 73 (by decide) 34453298880 8147739600 ?_ witnessGap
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
