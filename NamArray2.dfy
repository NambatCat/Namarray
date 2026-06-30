// Version of NamArray, but "Nam" is only added once 3 elements are added to s - no partial "N" or "Na"
class NamArray2<T(0)> {
    ghost var s: seq<T> 
    ghost var NamString: string 
    ghost const max: nat 
    ghost var Repr: set<object> 

    var a: array<T> 
    var ns: array<char> 
    var count: nat
    var namcount: nat

    ghost predicate Valid()
        reads this, Repr
        ensures Valid() ==> this in Repr
        ensures Valid() ==> |s| <= max 
        ensures Valid() ==> |NamString| <= max 
        ensures Valid() ==> |NamString| % 3 == 0
        ensures Valid() ==> |NamString| == |s| - (|s| % 3)
        ensures Valid() ==> (forall c :: 0 <= c < |NamString| ==>
            if c % 3 == 0 then      NamString[c] == 'N'
            else if c % 3 == 1 then NamString[c] == 'a'
            else                    NamString[c] == 'm'
        ) 
    {
        this in Repr &&
        a in Repr &&
        ns in Repr &&
        a != ns && 
        |s| == count <= a.Length == ns.Length == max && 
        s == a[..count] && 
        namcount == count - (count % 3) &&
        NamString == ns[..namcount] &&
        |NamString| == namcount &&
        |NamString| == count - (count % 3) &&
        forall c :: 0 <= c < namcount ==> (
            if c % 3 == 0 then      ns[c] == 'N'
            else if c % 3 == 1 then ns[c] == 'a'
            else                    ns[c] == 'm'
        )
    }

    constructor(max: nat)
        ensures Valid() && fresh(Repr) 
        ensures s == []
        ensures NamString == []
        ensures this.max == max 
    {
        a := new T[max]; 
        ns := new char[max]; 
        count := 0; 
        namcount := 0;
        s, NamString, this.max, Repr := [], "", max, {this, a, ns};
    }

    function Size(): nat
        requires Valid()
        reads Repr
        ensures Size() == |s| 
    {
        count
    }

    function GetS(): seq<T>
        requires Valid()
        reads Repr
        ensures GetS() == s
    {
        a[..count]
    }

    function GetNamString(): string
        requires Valid()
        reads Repr
        ensures GetNamString() == NamString
    {
        ns[..namcount]
    }

    method Append(x: T)
        requires Valid()
        modifies Repr
        ensures Valid() && fresh(Repr - old(Repr))

        requires |s| < max 
        ensures s == old(s) + [x] 
        ensures (
            if |s| % 3 == 0 then NamString == old(NamString) + ['N'] + ['a'] + ['m']
            else NamString == old(NamString)
        )   
    {
        a[count] := x;

        count := count + 1;
        if (count % 3 == 0) {
            ns[count - 3], ns[count-2], ns[count - 1] := 'N', 'a', 'm';
            namcount := count;
        }

        s := old(s) + [x];
        if (count % 3 == 0) {
            NamString := old(NamString) + "Nam";
        }
    }
}

method testNamArray2()
{
    var na := new NamArray2<int>(10);
    assert na.Size() == 0;
    assert na.s == [];
    assert na.NamString == "";

    na.Append(1);
    na.Append(2);
    assert na.GetNamString() == "";
    na.Append(3);
    assert na.GetNamString() == "Nam";
    na.Append(4);
    na.Append(5);
    assert na.GetNamString() == "Nam";
    na.Append(6);
    
    assert na.Size() == 6;
    assert na.s == [1,2,3,4,5,6];
    assert na.NamString == "NamNam";
    var arr := na.GetS();
    var nam := na.GetNamString();
    assert arr == [1,2,3,4,5,6];
    assert nam == "NamNam";
    assert arr == na.s;
    assert nam == na.NamString;

    na.Append(7);
    na.Append(8);
    na.Append(9);
    na.Append(10);
    assert na.GetNamString() == "NamNamNam";
}