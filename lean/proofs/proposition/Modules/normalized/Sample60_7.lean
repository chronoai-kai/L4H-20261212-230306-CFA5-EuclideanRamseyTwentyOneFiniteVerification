import NatCertificate

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 27469522080 =
      [0, 3724680960, 7216569360, 7216569360, 39807527760, 39807527760, 42601038480, 55870214400, 55870214400, 59362102800, 59362102800, 65880294480, 78218300160, 94979364480, 94979364480, 101264763600, 110576466000, 121052131200, 121052131200, 134088514560, 134088514560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 7 27469522080 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 60 7 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 60 7 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 60 7 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 60 7 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 60 7 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 60 7 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 60 7 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 60 7 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 60 7 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 60 7 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 60 7 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 60 7 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 60 7 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 60 7 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 60 7 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 60 7 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 60 7 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 60 7 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 60 7 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 60 7 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 60 7 20 32590958400 = true := by
  decide +kernel

theorem exactSample_60_7 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 60 7 (by decide) 32590958400 27469522080 ?_ witnessGap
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
