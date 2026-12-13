import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 29099070000 =
      [0, 0, 33987713760, 33987713760, 35850054240, 35850054240, 59129310240, 59129310240, 67509842400, 75424789440, 75424789440, 86133247200, 86133247200, 110809258560, 110809258560, 119655375840, 119655375840, 134088514560, 134088514560, 136416440160, 136416440160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 9 29099070000 = 33987713760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 9 0 33987713760 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 9 1 33987713760 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 9 2 33987713760 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 9 3 33987713760 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 9 4 33987713760 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 9 5 33987713760 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 9 6 33987713760 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 9 7 33987713760 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 9 8 33987713760 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 9 9 33987713760 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 9 10 33987713760 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 9 11 33987713760 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 9 12 33987713760 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 9 13 33987713760 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 9 14 33987713760 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 9 15 33987713760 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 9 16 33987713760 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 9 17 33987713760 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 9 18 33987713760 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 9 19 33987713760 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 9 20 33987713760 = true := by
  decide +kernel

theorem exactSample_61_9 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((33987713760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 9 (by decide) 33987713760 29099070000 ?_ witnessGap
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
