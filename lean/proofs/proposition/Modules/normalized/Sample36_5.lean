import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 665121600 (.node 232792560 (.node 105814800 (.leaf 0) (.leaf 205405200)) (.node 581981400 (.leaf 465585120) .empty)) (.node 931170240 (.node 805820400 (.leaf 740703600) .empty) (.node 1343034000 (.leaf 1163962800) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1880247600 (.node 1662804000 (.node 1629547920 (.leaf 1496523600) .empty) (.node 1862340480 (.leaf 1829084400) .empty)) (.node 2095133040 (.node 2021619600 (.leaf 1995364800) .empty) (.node 2327925600 (.leaf 2161645200) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1375592400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3068629200 (.node 2807204400 (.node 2560718160 (.leaf 2533330800) (.leaf 2793510720)) (.node 2993047200 (.leaf 2909907000) .empty)) (.node 3491888400 (.node 3259095840 (.leaf 3133746000) .empty) (.node 3703518000 (.leaf 3670959600) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4338406800 (.node 4190266080 (.node 4157010000 (.leaf 3957473520) .empty) (.node 4323290400 (.leaf 4208173200) .empty)) (.node 4489570800 (.node 4423058640 (.leaf 4349545200) .empty) (.node 4861256400 (.leaf 4655851200) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3824449200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2433740400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5587021440 (.node 5320972800 (.node 5135130000 (.leaf 5121436320) (.leaf 5237832600)) (.node 5461671600 (.leaf 5396554800) .empty)) (.node 5998885200 (.node 5819814000 (.leaf 5653533600) .empty) (.node 6052606560 (.leaf 6031443600) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6750984240 (.node 6518191680 (.node 6484935600 (.leaf 6432426000) .empty) (.node 6666332400 (.leaf 6651216000) .empty)) (.node 7252383600 (.node 6983776800 (.leaf 6817496400) .empty) (.node 7565758200 (.leaf 7463055600) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6285399120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8147739600 (.node 7789597200 (.node 7736929200 (.leaf 7724480400) .empty) (.node 7981459200 (.leaf 7914947040) .empty)) (.node 8613324720 (.node 8359369200 (.leaf 8326810800) .empty) (.node 8760351600 (.leaf 8729721000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9311702400 (.node 8994258000 (.node 8979141600 (.leaf 8846117280) .empty) (.node 9145422000 (.leaf 9078909840) .empty)) (.node 9580309200 (.node 9544494960 (.leaf 9477982800) .empty) (.node 10010080080 (.leaf 9790981200) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8812861200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7648898400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4888643760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10687294800 (.node 10309384800 (.node 10117522800 (.leaf 10064854800) (.leaf 10242872640)) (.node 10654736400 (.leaf 10475665200) .empty)) (.node 11057646600 (.node 10941250320 (.leaf 10843232400) .empty) (.node 11174042880 (.leaf 11140786800) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11872420560 (.node 11473347600 (.node 11406835440 (.leaf 11322183600) .empty) (.node 11805908400 (.leaf 11639628000) .empty)) (.node 12338005680 (.node 11957072400 (.leaf 11908234800) .empty) (.node 12445448400 (.leaf 12392780400) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11307067200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13385572200 (.node 12803590800 (.node 12666654000 (.leaf 12637310400) .empty) (.node 13171158000 (.leaf 13015220400) .empty)) (.node 13634992800 (.node 13501968480 (.leaf 13468712400) .empty) (.node 13698946800 (.leaf 13650109200) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14284998000 (.node 14133834000 (.node 13967553600 (.leaf 13801273200) .empty) (.node 14236160400 (.leaf 14200346160) .empty)) (.node 14720706000 (.node 14665931280 (.leaf 14433138720) .empty) (.node 14898723840 (.leaf 14773374000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13734761040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12570798240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 15713497800 (.node 15343146000 (.node 15131516400 (.leaf 14994579600) (.leaf 15254038800)) (.node 15597101520 (.leaf 15364308960) .empty)) (.node 16026872400 (.node 15978034800 (.leaf 15796638000) .empty) (.node 16129198800 (.leaf 16062686640) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17101299600 (.node 16564086000 (.node 16528271760 (.leaf 16461759600) .empty) (.node 16993856880 (.leaf 16612923600) .empty)) (.node 17322505200 (.node 17293161600 (.leaf 17226649440) .empty) (.node 17581964400 (.leaf 17459442000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 16295479200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 18305960400 (.node 17692234560 (.node 17671071600 (.leaf 17625722400) .empty) (.node 18041423400 (.leaf 17925027120) .empty)) (.node 18457124400 (.node 18390612240 (.leaf 18354798000) .empty) (.node 37308070800 (.leaf 18623404800) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 37745650800 (.node 37579370400 (.node 37479602160 (.leaf 37413090000) .empty) (.node 37712394720 (.leaf 37694487600) .empty)) (.node 38078211600 (.node 37945187280 (.leaf 37911931200) .empty) (.node 38231701200 (.leaf 38199142800) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 37315278000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 17596378800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14965236000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10052406000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 39369330000 (.node 38992753800 (.node 38834031600 (.leaf 38643564960) (.leaf 38909613600)) (.node 39341942640 (.leaf 39109150080) .empty)) (.node 39574735200 (.node 39485199600 (.leaf 39468920400) .empty) (.node 39643203600 (.leaf 39635996400) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 40239856800 (.node 40040320320 (.node 40022413200 (.leaf 39807527760) .empty) (.node 40156716600 (.leaf 40073576400) .empty)) (.node 40505905440 (.node 40406137200 (.leaf 40273112880) .empty) (.node 40559626800 (.leaf 40527068400) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 39741015600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 41796846000 (.node 41570100000 (.node 41237539200 (.leaf 41161957200) (.leaf 41437075680)) (.node 41718877200 (.leaf 41669868240) .empty)) (.node 41971129200 (.node 41902660800 (.leaf 41813125200) .empty) (.node 42245002800 (.leaf 42135453360) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 42601038480 (.node 42431734800 (.node 42401502000 (.leaf 42368245920) .empty) (.node 42567782400 (.leaf 42484642200) .empty)) (.node 42887552400 (.node 42833831040 (.leaf 42734062800) .empty) (.node 43489882800 (.leaf 43066623600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 42350338800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 40738698000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 44141050800 (.node 43997793840 (.node 43765001280 (.leaf 43565464800) (.leaf 43898025600)) (.node 44124771600 (.leaf 44046802800) .empty)) (.node 44463378960 (.node 44299054800 (.leaf 44230586400) .empty) (.node 44678264400 (.leaf 44572928400) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45061988400 (.node 44812567800 (.node 44759660400 (.leaf 44729427600) .empty) (.node 44928964080 (.leaf 44895708000) .empty)) (.node 45817808400 (.node 45394549200 (.leaf 45161756640) .empty) (.node 45931762800 (.leaf 45860134320) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44696171520 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 46900854000 (.node 46452697200 (.node 46225951200 (.leaf 46129683600) .empty) (.node 46558512000 (.leaf 46468976400) .empty)) (.node 47057353200 (.node 47024097120 (.leaf 47006190000) .empty) (.node 47140493400 (.leaf 47087586000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 47722474800 (.node 47389914000 (.node 47256889680 (.leaf 47223633600) .empty) (.node 47556194400 (.leaf 47489682240) .empty)) (.node 48188059920 (.node 48145734000 (.leaf 47955267360) .empty) (.node 48420852480 (.leaf 48259688400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 47174727600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46092926880 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 43532208720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 49334115600 (.node 48886437600 (.node 48780622800 (.leaf 48553876800) (.leaf 48796902000)) (.node 49228779600 (.leaf 49119230160) .empty)) (.node 49468419000 (.node 49415511600 (.leaf 49385278800) .empty) (.node 49551559200 (.leaf 49502653200) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 50540490000 (.node 49884120000 (.node 49817607840 (.leaf 49717839600) .empty) (.node 50515985520 (.leaf 50050400400) .empty)) (.node 50748778080 (.node 50632381800 (.leaf 50587614000) .empty) (.node 51108548400 (.leaf 50881802400) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 49584815280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 51912740880 (.node 51713204400 (.node 51447155760 (.leaf 51214363200) .empty) (.node 51830578800 (.leaf 51743437200) .empty)) (.node 52145533440 (.node 52104452400 (.leaf 52045765200) .empty) (.node 52378326000 (.leaf 52212045600) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 53436474000 (.node 52960307400 (.node 52915539600 (.leaf 52868415600) .empty) (.node 53209728000 (.leaf 53076703680) .empty)) (.node 53775081360 (.node 53542288800 (.leaf 53452753200) .empty) (.node 54158504400 (.leaf 54071362800) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 52843911120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 51124827600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 55171836720 (.node 54539971200 (.node 54432378000 (.leaf 54373690800) (.leaf 54473459040)) (.node 54951296400 (.leaf 54706251600) .empty)) (.node 55404629280 (.node 55288233000 (.leaf 55243465200) .empty) (.node 55764399600 (.leaf 55537653600) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 56701616400 (.node 56335799520 (.node 56103006960 (.leaf 55870214400) .empty) (.node 56568592080 (.leaf 56399288400) .empty)) (.node 56867896800 (.node 56801384640 (.leaf 56760303600) .empty) (.node 57266969760 (.leaf 57034177200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 55780678800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 58430932560 (.node 57616158600 (.node 57571390800 (.leaf 57366738000) .empty) (.node 58198140000 (.leaf 57669066000) .empty)) (.node 58896517680 (.node 58824889200 (.leaf 58727214000) .empty) (.node 59088229200 (.leaf 59029542000) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 59827687920 (.node 59528383200 (.node 59362102800 (.leaf 59195822400) .empty) (.node 59694663600 (.leaf 59594895360) .empty)) (.node 59996991600 (.node 59944084200 (.leaf 59899316400) .empty) (.node 60526065600 (.leaf 60293273040) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 59129310240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 57279222000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 54240666480 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 48457609200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 38410772400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 36 5 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (36 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 11639628000 =
      [0, 0, 0, 18623404800, 18623404800, 18623404800, 27935107200, 27935107200, 29099070000, 29099070000, 38410772400, 52378326000, 52378326000, 55870214400, 55870214400, 55870214400, 66345879600, 66345879600, 71001730800, 71001730800, 80313433200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 36 5 11639628000 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 36 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 36 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 36 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 36 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 36 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 36 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 36 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 36 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 36 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 36 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 36 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 36 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 36 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 36 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 36 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 36 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 36 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 36 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 36 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 36 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 36 5 20 phases = true := by
  decide +kernel

theorem exactSample_36_5 :
    ramseyMaxGap ((36 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 36 5 (by decide) 18623404800 11639628000 phases ?_ phasesBound witnessGap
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
