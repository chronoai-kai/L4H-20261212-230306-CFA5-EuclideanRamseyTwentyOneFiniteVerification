import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 26305559280 =
      [0, 6052606560, 10708457760, 10708457760, 43299416160, 43299416160, 43765001280, 58198140000, 58198140000, 62853991200, 62853991200, 69372182880, 78218300160, 97307290080, 97307290080, 102428726400, 109412503200, 123380056800, 123380056800, 136416440160, 136416440160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 7 26305559280 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 7 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 7 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 7 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 7 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 7 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 7 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 7 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 7 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 7 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 7 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 7 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 7 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 7 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 7 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 7 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 7 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 7 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 7 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 7 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 7 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 7 20 32590958400 = true := by
  decide +kernel

theorem exactSample_59_7 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 7 (by decide) 32590958400 26305559280 ?_ witnessGap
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
