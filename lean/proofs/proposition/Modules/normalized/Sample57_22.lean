import NatCertificate

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (22 * (maximumGapScale / 10) : ℕ) 30263032800 =
      [0, 0, 32125373280, 32125373280, 51679948320, 51679948320, 62388406080, 62388406080, 67975427520, 67975427520, 93582609120, 93582609120, 97307290080, 97307290080, 108946918080, 108946918080, 114068354400, 118724205600, 118724205600, 128501493120, 128501493120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 22 30263032800 = 32125373280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 57 22 0 32125373280 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 57 22 1 32125373280 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 57 22 2 32125373280 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 57 22 3 32125373280 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 57 22 4 32125373280 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 57 22 5 32125373280 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 57 22 6 32125373280 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 57 22 7 32125373280 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 57 22 8 32125373280 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 57 22 9 32125373280 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 57 22 10 32125373280 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 57 22 11 32125373280 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 57 22 12 32125373280 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 57 22 13 32125373280 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 57 22 14 32125373280 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 57 22 15 32125373280 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 57 22 16 32125373280 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 57 22 17 32125373280 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 57 22 18 32125373280 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 57 22 19 32125373280 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 57 22 20 32125373280 = true := by
  decide +kernel

theorem exactSample_57_22 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((22 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 57 22 (by decide) 32125373280 30263032800 ?_ witnessGap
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
