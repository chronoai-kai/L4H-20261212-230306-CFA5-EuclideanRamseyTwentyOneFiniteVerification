import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 28633484880 =
      [0, 1396755360, 3724680960, 3724680960, 36315639360, 36315639360, 41437075680, 53542288800, 53542288800, 55870214400, 55870214400, 62388406080, 78218300160, 92651438880, 92651438880, 100100800800, 111740428800, 118724205600, 118724205600, 131760588960, 131760588960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 7 28633484880 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 7 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 7 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 7 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 7 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 7 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 7 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 7 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 7 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 7 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 7 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 7 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 7 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 7 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 7 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 7 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 7 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 7 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 7 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 7 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 7 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 7 20 32590958400 = true := by
  decide +kernel

theorem exactSample_61_7 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 7 (by decide) 32590958400 28633484880 ?_ witnessGap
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
