#ifdef NDEBUG
#error Assertions are required to verify this certificate
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
using namespace std;
using Row=array<int,10>;
using Block=array<Row,9>;
int rankRow(const Row&p) {
    int z=0;
    for(int i=0;i<10;i++) z=(10-i)*z+count_if(p.begin()+i+1,p.end(),[&](int x){return x<p[i];});
    return z;
}
int main(){
    Row id{0,1,2,3,4,5,6,7,8,9};
    // Generators +1,+i,-i*z,1/z on the projective line of order nine.
    array<Row,4> gens={Row{1,2,0,4,5,3,7,8,6,9},Row{3,4,5,6,7,8,0,1,2,9},Row{0,6,3,1,7,4,2,8,5,9},Row{9,1,2,6,5,4,3,8,7,0}};
    for(auto g:gens){sort(g.begin(),g.end());assert(g==id);}
    ifstream f("ten10.txt");string s;
    vector<bool> taken(3628800);
    int total=0;
    for(int k=0;k<451;k++){
        Block base;
        for(Row& p:base){assert(f>>s);assert(s.size()==10);
            for(int i=0;i<10;i++){assert(isdigit(s[i]));p[i]=s[i]-'0';}}
        sort(base.begin(),base.end());
        set<Block> blocks{base};
        queue<Block> frontier;frontier.push(base);
        while(!frontier.empty()){
            auto ps=frontier.front();frontier.pop();
            array<int,10> cols{};
            for(auto p:ps){
                auto q=p;sort(q.begin(),q.end());assert(q==id);
                int rank=rankRow(p);assert(!taken[rank]);taken[rank]=true;
                for(int i:id)cols[i]|=1<<p[i];
            }
            for(int i:id)assert(cols[i]==1023-(1<<i));
            for(auto g:gens){
                Block next;
                for(int j=0;j<9;j++)for(int i:id)next[j][g[i]]=g[ps[j][i]];
                sort(next.begin(), next.end());
                if(blocks.insert(next).second)frontier.push(next);
            }
        }
        total+=blocks.size();
    }
    assert(!(f>>s));int n=0;
    Row p=id;
    do {
        bool ok=true;for(int i:id)if(p[i]==i)ok=false;
        assert(taken[n]==ok);n++;
    } while(next_permutation(p.begin(),p.end()));
    cout<<"Exactly matched all "<<n<<" permutations by lexicographic rank. Sets "<<total<<endl;
}
