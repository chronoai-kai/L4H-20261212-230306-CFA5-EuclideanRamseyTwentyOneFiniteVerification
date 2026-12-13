import NatCertificate

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 51214363200 =
      [0, 0, 12803590800, 12803590800, 31426995600, 31426995600, 40738698000, 40738698000, 41902660800, 41902660800, 74493619200, 74493619200, 96608912400, 96608912400, 97772875200, 97772875200, 111740428800, 111740428800, 116396280000, 133855722000, 133855722000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 5 51214363200 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 64 5 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 64 5 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 64 5 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 64 5 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 64 5 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 64 5 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 64 5 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 64 5 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 64 5 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 64 5 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 64 5 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 64 5 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 64 5 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 64 5 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 64 5 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 64 5 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 64 5 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 64 5 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 64 5 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 64 5 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 64 5 20 32590958400 = true := by
  decide +kernel

theorem exactSample_64_5 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 64 5 (by decide) 32590958400 51214363200 ?_ witnessGap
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
