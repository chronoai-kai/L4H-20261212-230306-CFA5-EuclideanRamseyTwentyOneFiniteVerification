import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1125164040 (.node 670990320 (.node 376049520 (.node 181060880 (.leaf 174594420) .empty) (.leaf 498841200)) (.node 843873030 (.leaf 698377680) (.leaf 867681360))) (.node 1363499280 (.node 1280359080 (.node 1235591280 (.leaf 1163962800) .empty) (.leaf 1319157840)) (.node 1474352880 (.leaf 1458016560) (.leaf 1513151640))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2959791120 (.node 2345832720 (.node 2161645200 (.node 1888206320 (.leaf 1729316160) .empty) (.leaf 2222110800)) (.node 2593974240 (.leaf 2457254800) (.leaf 2615492880))) (.node 3456074160 (.node 3259095840 (.leaf 3026303280) (.leaf 3414290880)) (.node 3595351760 (.leaf 3491888400) (.leaf 3695581890))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4733448720 (.node 4364860500 (.node 3802278480 (.node 3738374640 (.leaf 3724680960) .empty) (.leaf 3824449200)) (.node 4566315600 (.leaf 4371326960) (.leaf 4689107280))) (.node 5199033840 (.node 5034139110 (.leaf 4888643760) (.leaf 5057947440)) (.node 5354228880 (.leaf 5315430120) (.leaf 5509423920))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6539354640 (.node 6078472400 (.node 5819814000 (.node 5703417720 (.leaf 5648282640) .empty) (.leaf 5919582240)) (.node 6412376880 (.leaf 6351911280) (.leaf 6536098800))) (.node 7216569360 (.node 6784240320 (.leaf 6647520880) (.leaf 6805758960)) (.node 7604556960 (.leaf 7449361920) (.leaf 7646340240))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5553765360 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3703518000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8561593040 (.node 7951703760 (.node 7893784080 (.node 7885847970 (.leaf 7785617840) .empty) (.leaf 7928640720)) (.node 8014715280 (.leaf 7992544560) (.leaf 8555126580))) (.node 9078909840 (.node 8879373360 (.node 8756581680 (.leaf 8742653920) .empty) (.leaf 8923714800)) (.node 9389299920 (.leaf 9248213520) (.leaf 9505696200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10542177360 (.node 9893683800 (.node 9866823120 (.node 9744031440 (.leaf 9699690000) .empty) (.leaf 9873143280)) (.node 10068278220 (.leaf 10010080080) (.leaf 10268738480))) (.node 10837786960 (.node 10726364880 (.leaf 10602642960) (.leaf 10729620720)) (.node 10996025040 (.leaf 10974506400) (.leaf 11018847840))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9544494960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12141969840 (.node 11872420560 (.node 11794823040 (.node 11639628000 (.leaf 11406835440) .empty) (.leaf 11836606320)) (.node 12076114050 (.leaf 11975883920) (.leaf 12084050160))) (.node 12946847760 (.node 12745392660 (.leaf 12204981360) (.leaf 12932920000)) (.node 13113980880 (.leaf 13069639440) (.leaf 13269175920))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14057089200 (.node 13695962280 (.node 13579566000 (.node 13438479600 (.leaf 13424370960) .empty) (.leaf 13618364760)) (.node 13889956080 (.leaf 13734761040) (.leaf 13934297520))) (.node 14258544300 (.node 14083949880 (.leaf 14063409360) (.leaf 14200346160)) (.node 14732443440 (.leaf 14445390960) (.leaf 14919886800))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13307974680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11174042880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7682154480 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16029430560 (.node 15597101520 (.node 15209113920 (.node 15186291120 (.leaf 15164772480) .empty) (.leaf 15364308960)) (.node 15985089120 (.leaf 15829894080) (.leaf 16026872400))) (.node 16395247440 (.node 16266380130 (.node 16166150000 (.leaf 16062686640) .empty) (.leaf 16274316240)) (.node 17110253160 (.leaf 16935658740) (.leaf 17123186080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17769832080 (.node 17498240760 (.node 17304246960 (.node 17259905520 (.leaf 17137113840) .empty) (.leaf 17459442000)) (.node 17628745680 (.leaf 17614637040) (.leaf 17755723440))) (.node 18124563600 (.node 17925027120 (.leaf 17886228360) (.leaf 18080222160)) (.node 18253675440 (.leaf 18247355280) (.leaf 18274215960))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17130793680 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19554575040 (.node 19218319120 (.node 19110152880 (.node 18989221680 (.leaf 18635657040) .empty) (.leaf 19118088990)) (.node 19357596720 (.leaf 19355038560) (.leaf 19399380000))) (.node 40026626640 (.node 39940552080 (.leaf 19787367600) (.leaf 39962722800)) (.node 40061483280 (.leaf 40040320320) (.leaf 40188461040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 41307746480 (.node 40738698000 (.node 40420139760 (.node 40350710400 (.leaf 40308927120) .empty) (.leaf 40505905440)) (.node 40913292420 (.leaf 40805210160) (.leaf 41171027040))) (.node 41669868240 (.node 41542890480 (.leaf 41419168560) (.leaf 41603356080)) (.node 42135453360 (.leaf 42035685120) (.leaf 42251849640))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 40273112880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18448810380 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 43094010960 (.node 42639837240 (.node 42529410000 (.node 42468014160 (.leaf 42445843440) .empty) (.leaf 42601038480)) (.node 42921128250 (.leaf 42897319920) (.leaf 43014891920))) (.node 43765001280 (.node 43583940400 (.leaf 43266160080) (.leaf 43590406860)) (.node 44152988880 (.leaf 44130818160) (.leaf 44216892720))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 44928964080 (.node 44540976480 (.node 44463378960 (.node 44378727120 (.leaf 44251749360) .empty) (.leaf 44499193200)) (.node 44696171520 (.leaf 44610405840) (.leaf 44722037360))) (.node 45609434640 (.node 45103558500 (.leaf 44995476240) (.leaf 45498012560)) (.node 45793622160 (.leaf 45733156560) (.leaf 45860134320))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 44230586400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 46830103320 (.node 46636109520 (.node 46442115720 (.node 46325719440 (.leaf 46225951200) .empty) (.leaf 46480914480)) (.node 46719676080 (.leaf 46658280240) (.leaf 46791304560))) (.node 47205158000 (.node 47087586000 (.leaf 46913826960) (.leaf 47111394330)) (.node 47456426160 (.leaf 47284277040) (.leaf 47774206480))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 48689459280 (.node 48343254960 (.node 48188059920 (.node 47955267360 (.leaf 47829917520) .empty) (.leaf 48321084240)) (.node 48568993200 (.leaf 48420852480) (.leaf 48653645040))) (.node 49119230160 (.node 48886437600 (.leaf 48731242560) (.leaf 48912303440)) (.node 49293824580 (.leaf 49185742320) (.leaf 49688278640))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 47780672940 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 46161395280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 42290648400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15028053040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 50632381800 (.node 50050400400 (.node 49963103190 (.node 49923422640 (.leaf 49869339520) .empty) (.leaf 49983888240)) (.node 50416217280 (.leaf 50351661360) (.leaf 50515985520))) (.node 50981570640 (.node 50848546320 (.node 50826375600 (.leaf 50671180560) .empty) (.leaf 50909942160)) (.node 51277852080 (.leaf 51104093040) (.leaf 51280875360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 52378326000 (.node 51964472560 (.node 51474543120 (.node 51404829840 (.leaf 51395424080) .empty) (.leaf 51646692240)) (.node 52020183600 (.leaf 51970939020) (.leaf 52145533440))) (.node 52759259280 (.node 52533521040 (.leaf 52511350320) (.leaf 52611118560)) (.node 52921508640 (.leaf 52843911120) (.leaf 53076703680))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 51301660410 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 54153369270 (.node 53484090660 (.node 53407514160 (.node 53376008400 (.leaf 53309496240) .empty) (.leaf 53419045680)) (.node 54059605600 (.leaf 53989966800) (.leaf 54113688720))) (.node 54551056560 (.node 54434660280 (.leaf 54240666480) (.leaf 54541927440)) (.node 54706251600 (.leaf 54606483360) (.leaf 54822647880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 56154738640 (.node 55468118160 (.node 55100208240 (.node 55038812400 (.leaf 55016641680) .empty) (.leaf 55171836720)) (.node 55595095920 (.leaf 55471141440) (.leaf 55836958320))) (.node 56568592080 (.node 56210449680 (.leaf 56161205100) (.leaf 56335799520)) (.node 56723787120 (.leaf 56701616400) (.leaf 56801384640))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 54861446640 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 53102569520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 57674356740 (.node 57499762320 (.node 57292835600 (.node 57111774720 (.leaf 57034177200) .empty) (.leaf 57320691120)) (.node 57597780240 (.leaf 57566274480) (.leaf 57609311760))) (.node 58430932560 (.node 58303954800 (.node 58249871680 (.leaf 58180232880) .empty) (.leaf 58343635350)) (.node 58732193520 (.leaf 58624926360) (.leaf 58741322640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 59785362000 (.node 59229078480 (.node 59051712720 (.node 59012913960 (.leaf 58896517680) .empty) (.leaf 59206907760)) (.node 59362102800 (.leaf 59290474320) (.leaf 59661407520))) (.node 60351471180 (.node 60093736560 (.leaf 59901201360) (.leaf 60345004720)) (.node 60526065600 (.leaf 60400715760) (.leaf 60676696080))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 58796749440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 61756540560 (.node 61224443280 (.node 60991650720 (.node 60914053200 (.leaf 60891882480) .empty) (.leaf 61139791440)) (.node 61483101680 (.leaf 61302040800) (.leaf 61510957200))) (.node 62533901430 (.node 61864622820 (.leaf 61799577840) (.leaf 62494220880)) (.node 62776393680 (.leaf 62621198640) (.leaf 62815192440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 63851673600 (.node 63419344560 (.node 63203180040 (.node 63086783760 (.leaf 62970387480) .empty) (.leaf 63397173840)) (.node 63552368880 (.leaf 63480740400) (.leaf 63578234720))) (.node 64535270800 (.node 64091467440 (.leaf 63975628080) (.leaf 64284002640)) (.node 64716331680 (.leaf 64590981840) (.leaf 64866962160))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 62931588720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 60758858160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 56949525360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 65701223280 (.node 65385610290 (.node 65181916800 (.node 65104319280 (.leaf 65082148560) .empty) (.leaf 65330057520)) (.node 65492306880 (.leaf 65414709360) (.leaf 65673367760))) (.node 66684486960 (.node 66054888900 (.node 65989843920 (.leaf 65946806640) .empty) (.leaf 66394888560)) (.node 66811464720 (.leaf 66724167510) (.leaf 66966659760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 68041939680 (.node 67609610640 (.node 67393446120 (.node 67277049840 (.leaf 67121854800) .empty) (.leaf 67587439920)) (.node 67768500800 (.leaf 67671006480) (.leaf 67934346480))) (.node 68781247920 (.node 68474268720 (.leaf 68165894160) (.leaf 68725536880)) (.node 69057228240 (.leaf 68906597760) (.leaf 69139390320))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 67005458520 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 70245154980 (.node 69682572960 (.node 69520323600 (.node 69372182880 (.leaf 69294585360) .empty) (.leaf 69575876370)) (.node 69891489360 (.leaf 69863633840) (.leaf 70137072720))) (.node 71156925840 (.node 70585154640 (.leaf 70432682320) (.leaf 71001730800)) (.node 71312120880 (.leaf 71195724600) (.leaf 71467315920))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 72664534800 (.node 72124612560 (.node 71866388880 (.node 71777706000 (.leaf 71758306620) .empty) (.leaf 71958766880)) (.node 72232205760 (.leaf 72139827760) (.leaf 72356160240))) (.node 72915802960 (.node 72864071280 (.leaf 72708876240) (.leaf 72888575760)) (.node 73096863840 (.leaf 72971514000) (.leaf 73247494320))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 71583712200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 69272414640 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 74327338800 (.node 73766142450 (.node 73562448960 (.node 73484851440 (.leaf 73462680720) .empty) (.leaf 73710589680)) (.node 74053899920 (.leaf 73837567440) (.leaf 74081755440))) (.node 74998003080 (.node 74622948400 (.leaf 74435421060) (.leaf 74726411760)) (.node 75308393160 (.leaf 75191996880) (.leaf 75347191920))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 76330093840 (.node 75967972080 (.node 75773978280 (.node 75657582000 (.leaf 75502386960) .empty) (.leaf 75948572700)) (.node 76302238320 (.leaf 76056654960) (.leaf 76314878640))) (.node 76899142320 (.node 76546426320 (.leaf 76422471840) (.leaf 76854800880)) (.node 77078841840 (.leaf 77054337360) (.leaf 77106069040))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 75385990680 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 78244166000 (.node 77752715040 (.node 77675117520 (.node 77519922480 (.leaf 77287129920) .empty) (.leaf 77719458960)) (.node 77956408530 (.leaf 77900855760) (.leaf 78027833520))) (.node 78800281560 (.node 78517604880 (.leaf 78272021520) (.leaf 78625687140)) (.node 78916677840 (.leaf 78813214480) (.leaf 79188269160))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 80505144720 (.node 79964244360 (.node 79576256760 (.node 79537458000 (.leaf 79382262960) .empty) (.leaf 79847848080)) (.node 80246921040 (.leaf 80138838780) (.leaf 80492504400))) (.node 81045066960 (.node 80736692400 (.leaf 80520359920) (.leaf 80808117390)) (.node 81244603440 (.leaf 81089408400) (.leaf 81477396000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 79227067920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 77161780080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 73329656400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 64949124240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 49799700720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 9 24365621280) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 57111774720 =
      [0, 0, 775975200, 9234104880, 13889956080, 20485745280, 23589646080, 25917571680, 27547119600, 29099070000, 30418227840, 32202970800, 56568592080, 56568592080, 64173149040, 75424789440, 83029346400, 105299834640, 108170942880, 114456342000, 117172255200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 9 57111774720 = 24365621280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 9 20 phases = true := by
  decide +kernel

theorem exactSample_53_9 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((24365621280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 9 (by decide) 24365621280 57111774720 phases ?_ phasesBound witnessGap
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
