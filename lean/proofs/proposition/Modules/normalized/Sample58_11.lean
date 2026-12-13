import NatCertificate

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 78423705360 =
      [0, 657296640, 2738736000, 11721790080, 15884668800, 18842503680, 20403583200, 31906274400, 32946994080, 39848608800, 40368968640, 42669506880, 50392742400, 54035261280, 54035261280, 83942258400, 87064417440, 102949086240, 107632324800, 112370338080, 114972137280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 11 78423705360 = 29906997120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 58 11 0 29906997120 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 58 11 1 29906997120 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 58 11 2 29906997120 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 58 11 3 29906997120 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 58 11 4 29906997120 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 58 11 5 29906997120 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 58 11 6 29906997120 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 58 11 7 29906997120 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 58 11 8 29906997120 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 58 11 9 29906997120 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 58 11 10 29906997120 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 58 11 11 29906997120 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 58 11 12 29906997120 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 58 11 13 29906997120 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 58 11 14 29906997120 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 58 11 15 29906997120 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 58 11 16 29906997120 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 58 11 17 29906997120 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 58 11 18 29906997120 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 58 11 19 29906997120 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 58 11 20 29906997120 = true := by
  decide +kernel

theorem exactSample_58_11 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29906997120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 58 11 (by decide) 29906997120 78423705360 ?_ witnessGap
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
