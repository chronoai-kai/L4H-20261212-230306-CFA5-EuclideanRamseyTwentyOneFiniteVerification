import NatCertificate

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 24276938400 =
      [0, 4190266080, 4788875520, 9511238880, 12005444880, 15597101520, 45195012720, 45195012720, 47589450480, 56867896800, 61058162880, 65348197200, 66545416080, 72464998320, 77619690720, 96575656320, 99568703520, 103260128400, 106785272880, 123247032480, 125042860800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 7 24276938400 = 29597911200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 57 7 0 29597911200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 57 7 1 29597911200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 57 7 2 29597911200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 57 7 3 29597911200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 57 7 4 29597911200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 57 7 5 29597911200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 57 7 6 29597911200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 57 7 7 29597911200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 57 7 8 29597911200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 57 7 9 29597911200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 57 7 10 29597911200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 57 7 11 29597911200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 57 7 12 29597911200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 57 7 13 29597911200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 57 7 14 29597911200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 57 7 15 29597911200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 57 7 16 29597911200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 57 7 17 29597911200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 57 7 18 29597911200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 57 7 19 29597911200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 57 7 20 29597911200 = true := by
  decide +kernel

theorem exactSample_57_7 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((29597911200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 57 7 (by decide) 29597911200 24276938400 ?_ witnessGap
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
