import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 517316800 (.node 342342000 (.node 77597520 (.leaf 0) (.leaf 105814800)) (.node 465585120 (.leaf 387987600) .empty)) (.node 646646000 (.node 626749200 (.leaf 616215600) .empty) (.node 853572720 (.leaf 775975200) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1629547920 (.node 1522105200 (.node 1396755360 (.leaf 1293292000) (.leaf 1422621200)) (.node 1587222000 (.leaf 1551950400) .empty)) (.node 1939938000 (.node 1862340480 (.leaf 1745944200) .empty) (.node 2095133040 (.leaf 2010481200) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1163962800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2715913200 (.node 2405523120 (.node 2327925600 (.leaf 2198596400) (.leaf 2396394000)) (.node 2433740400 (.leaf 2417461200) .empty)) (.node 2909907000 (.node 2856999600 (.leaf 2793510720) .empty) (.node 2974571600 (.leaf 2954674800) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3362559200 (.node 3259095840 (.node 3181498320 (.leaf 3103900800) .empty) (.node 3312817200 (.leaf 3280258800) .empty)) (.node 3647083440 (.node 3491888400 (.leaf 3369366000) .empty) (.node 3850030800 (.leaf 3750546800) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3001798800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2122520400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4423058640 (.node 4190266080 (.node 4138534400 (.leaf 3957473520) (.leaf 4176572400)) (.node 4338406800 (.leaf 4208173200) .empty)) (.node 4655851200 (.node 4526522000 (.leaf 4450446000) .empty) (.node 4761666000 (.leaf 4745386800) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5302497200 (.node 5184925200 (.node 5121436320 (.leaf 4914509600) .empty) (.node 5237832600 (.leaf 5199033840) .empty)) (.node 5608184400 (.node 5587021440 (.leaf 5431826400) .empty) (.node 5819814000 (.leaf 5640742800) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4888643760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6285399120 (.node 6078472400 (.node 6031443600 (.leaf 5975009040) (.leaf 6052606560)) (.node 6230624400 (.leaf 6207801600) .empty)) (.node 6518191680 (.node 6432426000 (.leaf 6401795400) .empty) (.node 6750984240 (.leaf 6536098800) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7512850800 (.node 7113106000 (.node 6983776800 (.leaf 6854447600) .empty) (.node 7431454800 (.leaf 7216569360) .empty)) (.node 7630422800 (.node 7565758200 (.leaf 7526959440) .empty) (.node 7889081200 (.leaf 7759752000) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6799993200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5956750800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3879876000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8326810800 (.node 8010802800 (.node 7968668400 (.leaf 7936110000) (.leaf 7992544560)) (.node 8284676400 (.leaf 8147739600) .empty)) (.node 8406398000 (.node 8380532160 (.leaf 8359369200) .empty) (.node 8665056400 (.leaf 8535727200) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9222166800 (.node 8864024400 (.node 8846117280 (.leaf 8782628400) .empty) (.node 9205887600 (.leaf 9078909840) .empty)) (.node 9544494960 (.node 9441031600 (.leaf 9311702400) .empty) (.node 9777287520 (.leaf 9759380400) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 8768519760 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10230620400 (.node 10064854800 (.node 9893683800 (.leaf 9863053200) (.leaf 10010080080)) (.node 10217006800 (.leaf 10087677600) .empty)) (.node 10475665200 (.node 10320470160 (.leaf 10264035600) .empty) (.node 10654736400 (.leaf 10604994400) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 11110554000 (.node 10992982000 (.node 10863652800 (.leaf 10708457760) .empty) (.node 11096445360 (.leaf 11057646600) .empty)) (.node 11406835440 (.node 11380969600 (.leaf 11174042880) .empty) (.node 11550092400 (.leaf 11533813200) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 10687294800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 9790981200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 12118906800 (.node 11957072400 (.node 11845033200 (.leaf 11768957200) (.leaf 11872420560)) (.node 12105213120 (.leaf 12027615600) .empty)) (.node 12415603200 (.node 12338005680 (.leaf 12156944800) .empty) (.node 12544932400 (.leaf 12445448400) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 13293680400 (.node 13036383360 (.node 12982662000 (.leaf 12803590800) .empty) (.node 13191578400 (.leaf 13113980880) .empty)) (.node 13385572200 (.node 13340804400 (.leaf 13320907600) .empty) (.node 13501968480 (.leaf 13438479600) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 12570798240 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 13967553600 (.node 13878018000 (.node 13661247600 (.leaf 13625211600) (.leaf 13861738800)) (.node 13899085200 (.leaf 13889956080) .empty)) (.node 14226212000 (.node 14200346160 (.leaf 14096882800) .empty) (.node 14284998000 (.leaf 14236160400) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 14773374000 (.node 14665931280 (.node 14549535000 (.leaf 14433138720) .empty) (.node 14743528800 (.leaf 14708257200) .empty)) (.node 15002187200 (.node 14898723840 (.leaf 14872858000) .empty) (.node 15364308960 (.leaf 15131516400) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 14355541200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 13579566000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 11639628000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7914947040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 15829894080 (.node 15679263600 (.node 15648833200 (.leaf 15519504000) (.leaf 15668730000)) (.node 15778162400 (.leaf 15713497800) .empty)) (.node 16189664400 (.node 15953137200 (.leaf 15907491600) .empty) (.node 16295479200 (.leaf 16217881680) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 17091874800 (.node 16993856880 (.node 16683466800 (.leaf 16612923600) (.leaf 16724307600)) (.node 17071454400 (.leaf 17036182800) .empty)) (.node 17692234560 (.node 17459442000 (.leaf 17226649440) .empty) (.node 17847429600 (.leaf 17733315600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 16564086000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 18623404800 (.node 18157819680 (.node 17996655600 (.leaf 17925027120) (.leaf 18041423400)) (.node 18354798000 (.leaf 18235417200) .empty)) (.node 37479602160 (.node 37376138800 (.leaf 37308070800) .empty) (.node 37515416400 (.leaf 37505468000) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 37987513200 (.node 37712394720 (.node 37675638000 (.leaf 37634797200) .empty) (.node 37945187280 (.leaf 37828791000) .empty)) (.node 38177979840 (.node 38052630000 (.leaf 38022784800) .empty) (.node 38643564960 (.leaf 38410772400) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 37564254000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 17882701200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 39109150080 (.node 38947986000 (.node 38834031600 (.leaf 38798760000) (.leaf 38876357520)) (.node 38992753800 (.leaf 38958519600) .empty)) (.node 39574735200 (.node 39306128400 (.leaf 39186747600) .empty) (.node 39892179600 (.leaf 39843342000) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 40505905440 (.node 40315438800 (.node 40273112880 (.leaf 40156716600) .empty) (.node 40464824400 (.leaf 40350710400) .empty)) (.node 41106265200 (.node 40971490560 (.leaf 40738698000) .empty) (.node 41161957200 (.leaf 41126685600) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 39962722800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 42368245920 (.node 41634054000 (.node 41514673200 (.leaf 41437075680) (.leaf 41585216400)) (.node 42290648400 (.leaf 41902660800) .empty)) (.node 42529410000 (.node 42518876400 (.leaf 42484642200) .empty) (.node 42756233520 (.leaf 42678636000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 43454611200 (.node 43299416160 (.node 43195952800 (.leaf 43066623600) .empty) (.node 43424766000 (.leaf 43325282000) .empty)) (.node 43648605000 (.node 43532208720 (.leaf 43489882800) .empty) (.node 43842598800 (.leaf 43765001280) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 42792750000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 41204283120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 38684646000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 44299054800 (.node 44101257200 (.node 43971928000 (.leaf 43961979600) (.leaf 43997793840)) (.node 44230586400 (.leaf 44169325200) .empty)) (.node 44336401200 (.node 44320122000 (.leaf 44308183920) .empty) (.node 44572928400 (.leaf 44536892400) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 45006561600 (.node 44759660400 (.node 44747903200 (.leaf 44696171520) .empty) (.node 44877232400 (.leaf 44857335600) .empty)) (.node 45394549200 (.node 45161756640 (.leaf 45084159120) .empty) (.node 45653207600 (.leaf 45627341760) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 44618574000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 46241067600 (.node 45976530600 (.node 45817808400 (.leaf 45782536800) (.leaf 45860134320)) (.node 46170524400 (.leaf 46092926880) .empty)) (.node 46429182800 (.node 46353106800 (.leaf 46325719440) .empty) (.node 46626980400 (.leaf 46558512000) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 47087586000 (.node 46817170400 (.node 46664326800 (.leaf 46648047600) .empty) (.node 47024097120 (.leaf 46946499600) .empty)) (.node 47205158000 (.node 47140493400 (.leaf 47101694640) .empty) (.node 47489682240 (.leaf 47334487200) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 46636109520 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 45752691600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 47967519600 (.node 47722474800 (.node 47593145600 (.leaf 47543403600) (.leaf 47599952400)) (.node 47955267360 (.leaf 47877669840) .empty)) (.node 48110462400 (.node 48080617200 (.leaf 47981133200) .empty) (.node 48188059920 (.leaf 48133285200) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 48757108400 (.node 48420852480 (.node 48407158800 (.leaf 48369120800) .empty) (.node 48653645040 (.leaf 48438759600) .empty)) (.node 48992252400 (.node 48975973200 (.leaf 48886437600) .empty) (.node 49334115600 (.leaf 49119230160) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 48304456200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 50050400400 (.node 49817607840 (.node 49533083600 (.leaf 49429620240) (.leaf 49662412800)) (.node 49871329200 (.leaf 49838770800) .empty)) (.node 50262030000 (.node 50205595440 (.leaf 50187337200) .empty) (.node 50309058800 (.leaf 50283192960) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 50748778080 (.node 50567717200 (.node 50515985520 (.leaf 50461210800) .empty) (.node 50685289200 (.leaf 50632381800) .empty)) (.node 51030579600 (.node 50981570640 (.leaf 50766685200) .empty) (.node 51214363200 (.leaf 51085034000) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 50438388000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 49415511600 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 47510845200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 43913142000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 15441906480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 28 45 14898723840) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (28 * maximumGapScale : ℕ) 21
      (45 * (maximumGapScale / 10) : ℕ) 39109150080 =
      [0, 1862340480, 2560718160, 6518191680, 8380532160, 10242872640, 15597101520, 16761064320, 23046463440, 37945187280, 37945187280, 40040320320, 42833831040, 46558512000, 49119230160, 54706251600, 59594895360, 60293273040, 60526065600, 62155613520, 64017954000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 28 45 39109150080 = 14898723840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 28 45 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 28 45 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 28 45 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 28 45 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 28 45 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 28 45 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 28 45 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 28 45 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 28 45 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 28 45 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 28 45 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 28 45 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 28 45 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 28 45 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 28 45 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 28 45 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 28 45 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 28 45 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 28 45 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 28 45 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 28 45 20 phases = true := by
  decide +kernel

theorem exactSample_28_45 :
    ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((45 : ℕ) : ℝ)/10) =
      ((14898723840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 28 45 (by decide) 14898723840 39109150080 phases ?_ phasesBound witnessGap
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
