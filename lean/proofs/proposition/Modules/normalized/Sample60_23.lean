import NatCertificate

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (23 * (maximumGapScale / 10) : ℕ) 16528271760 =
      [0, 8380532160, 8380532160, 40971490560, 40971490560, 41902660800, 41902660800, 62853991200, 62853991200, 83805321600, 83805321600, 85202076960, 115930694880, 115930694880, 117793035360, 127104737760, 127104737760, 127570322880, 127570322880, 137347610400, 137347610400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 23 16528271760 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 60 23 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 60 23 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 60 23 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 60 23 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 60 23 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 60 23 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 60 23 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 60 23 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 60 23 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 60 23 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 60 23 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 60 23 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 60 23 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 60 23 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 60 23 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 60 23 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 60 23 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 60 23 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 60 23 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 60 23 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 60 23 20 32590958400 = true := by
  decide +kernel

theorem exactSample_60_23 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((23 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 60 23 (by decide) 32590958400 16528271760 ?_ witnessGap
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
