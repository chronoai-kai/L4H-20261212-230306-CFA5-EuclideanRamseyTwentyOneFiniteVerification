import TableIntervals

def accepted34 : List (ℕ × ℤ) :=
  [(3,15131516400),
  (4,18623404800),
  (5,18623404800),
  (6,16657600960),
  (13,18623404800),
  (39,18490380480),
  (40,18623404800),
  (41,18623404800),
  (55,18623404800),
  (82,18623404800),
  (88,18623404800),
  (115,18623404800),
  (129,18623404800),
  (130,18623404800),
  (131,18490380480),
  (157,18623404800),
  (164,16657600960),
  (165,18623404800),
  (166,18623404800),
  (167,15131516400)]

def rejected34_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,74493619200),
  (2,69837768000),
  (7,6983776800),
  (8,28866277440),
  (9,22580878320),
  (10,32590958400),
  (11,62388406080),
  (12,62853991200),
  (14,13967553600),
  (15,5819814000),
  (16,30220706880),
  (17,0),
  (18,27986838880),
  (19,3957473520),
  (20,14484870400),
  (21,50748778080),
  (22,55870214400),
  (23,35366562000),
  (24,6983776800)]

def rejected34_1 : List (ℕ × ℤ) :=
  [(25,2327925600),
  (26,680470560),
  (27,1951876080),
  (28,1396755360),
  (29,62853991200),
  (30,54812066400),
  (31,35447958000),
  (32,4190266080),
  (33,29649306960),
  (34,7914947040),
  (35,24831206400),
  (36,3653052480),
  (37,3259095840),
  (38,7914947040),
  (42,22348085760),
  (43,17692234560),
  (44,12105213120),
  (45,1163962800),
  (46,19427597280),
  (47,50262030000)]

def rejected34_2 : List (ℕ × ℤ) :=
  [(48,13967553600),
  (49,20718537840),
  (50,26604864000),
  (51,3957473520),
  (52,34918884000),
  (53,30263032800),
  (54,65181916800),
  (56,42833831040),
  (57,11639628000),
  (58,6983776800),
  (59,28167899760),
  (60,25818811200),
  (61,4190266080),
  (62,56420451360),
  (63,3841077240),
  (64,58198140000),
  (65,53542288800),
  (66,24676011360),
  (67,4655851200),
  (68,0)]

def rejected34_3 : List (ℕ × ℤ) :=
  [(69,11406835440),
  (70,3103900800),
  (71,25607181600),
  (72,10242872640),
  (73,5121436320),
  (74,11639628000),
  (75,2327925600),
  (76,6518191680),
  (77,26390211120),
  (78,2256297120),
  (79,3957473520),
  (80,20951330400),
  (81,10708457760),
  (83,48886437600),
  (84,44230586400),
  (85,0),
  (86,74493619200),
  (87,69837768000),
  (89,13036383360),
  (90,13967553600)]

def rejected34_4 : List (ℕ × ℤ) :=
  [(91,30030240240),
  (92,19482946560),
  (93,13184524080),
  (94,6052606560),
  (95,2327925600),
  (96,27935107200),
  (97,465585120),
  (98,7914947040),
  (99,13967553600),
  (100,3879876000),
  (101,28167899760),
  (102,7914947040),
  (103,3724680960),
  (104,14898723840),
  (105,65181916800),
  (106,60526065600),
  (107,35733657960),
  (108,40124972160),
  (109,6983776800),
  (110,13755924000)]

def rejected34_5 : List (ℕ × ℤ) :=
  [(111,11406835440),
  (112,5587021440),
  (113,1396755360),
  (114,49817607840),
  (116,53542288800),
  (117,9311702400),
  (118,4655851200),
  (119,3957473520),
  (120,12969871200),
  (121,18856197360),
  (122,3259095840),
  (123,52589955600),
  (124,12443820480),
  (125,1163962800),
  (126,6983776800),
  (127,21882500640),
  (128,17226649440),
  (132,5587021440),
  (133,36315639360),
  (134,7055405280)]

def rejected34_6 : List (ℕ × ℤ) :=
  [(135,10863652800),
  (136,0),
  (137,9925428240),
  (138,465585120),
  (139,4126777200),
  (140,57139992000),
  (141,55870214400),
  (142,38177979840),
  (143,30352568400),
  (144,14683838400),
  (145,13967553600),
  (146,10242872640),
  (147,4208173200),
  (148,62853991200),
  (149,48420852480),
  (150,2845242400),
  (151,35617261680),
  (152,11587896320),
  (153,0),
  (154,9354028320)]

def rejected34_7 : List (ℕ × ℤ) :=
  [(155,26771144400),
  (156,25607181600),
  (158,55870214400),
  (159,46092926880),
  (160,6983776800),
  (161,232792560),
  (162,3259095840),
  (163,32590958400),
  (168,48886437600),
  (169,44230586400)]

def rejected34 : List (ℕ × ℤ) := rejected34_0 ++ rejected34_1 ++ rejected34_2 ++ rejected34_3 ++ rejected34_4 ++ rejected34_5 ++ rejected34_6 ++ rejected34_7

theorem checked_keys_34 : (accepted34.map Prod.fst).toFinset ∪
    (rejected34.map Prod.fst).toFinset = Finset.range (5*34) := by
  decide +kernel

theorem period_card_34 : (tablePeriodIntervals 34 accepted34).card = 20 := by
  decide +kernel

theorem admissible_34 : ∀ entry ∈ accepted34, tableEntryAdmissible 34 entry := by
  intro entry member
  simp only [accepted34, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 34 rejected34_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 34 rejected34_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 34 rejected34_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 34 rejected34_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 34 rejected34_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 34 rejected34_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 34 rejected34_6 = true := by
  decide +kernel

private theorem rejection_7 : rejectionChecks 34 rejected34_7 = true := by
  decide +kernel

theorem checked_rejections_34 : ∀ entry ∈ rejected34,
    (((34-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((34 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 34 (by decide)
  simp only [rejected34, rejectionChecks_append,
    show (rejectionChecks 34 rejected34_0) = true from rejection_0, show (rejectionChecks 34 rejected34_1) = true from rejection_1, show (rejectionChecks 34 rejected34_2) = true from rejection_2, show (rejectionChecks 34 rejected34_3) = true from rejection_3, show (rejectionChecks 34 rejected34_4) = true from rejection_4, show (rejectionChecks 34 rejected34_5) = true from rejection_5, show (rejectionChecks 34 rejected34_6) = true from rejection_6, show (rejectionChecks 34 rejected34_7) = true from rejection_7, Bool.and_true]
